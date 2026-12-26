module
import Lean

/-! Read-only statement audit. This utility never imports a paper target into the
implementation. Two separate environments are opened by the inspection process. -/

open Lean

namespace DH5Audit

def requireThat (b : Bool) (failure : String) : IO Unit := do
  unless b do throw <| IO.userError failure

def declaration (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
  return c

def origin (env : Environment) (n : Name) : IO Name := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"No origin for {n}"
  return env.header.moduleNames[idx.toNat]!

def closure (out : IO.FS.Handle) (tag : String) (env : Environment) : IO Unit := do
  for n in env.header.moduleNames do
    out.putStrLn s!"{tag}\t{n}\t{← findOLean n}"
  IO.println s!"{tag} transitive modules including root {env.header.moduleNames.size}"

/-- Check the elaborated term against its declared type in its own environment. -/
def checkBody (env : Environment) (c : ConstantInfo) : IO Unit := do
  let some body := c.value? (allowOpaque := true)
    | throw <| IO.userError s!"No body {c.name}"
  let .ok ty := Kernel.check env {} body
    | throw <| IO.userError s!"Kernel typecheck failed {c.name}"
  requireThat (Kernel.isDefEqGuarded env {} ty c.type) s!"Type mismatch {c.name}"

/-- Read the binder domains even when the pretty-printer suppresses them in
`∀ η > 0` or `∃ ρ > 0`. Record scalar binders from the actual elaborated body. -/
def scalarBinders (decl : Name) (body : Expr) : IO Unit := do
  let names ← IO.mkRef (#[] : Array String)
  let record := fun (n : Name) (d : Expr) => do
    let n := n.eraseMacroScopes
    let ty := d.consumeMData
    if ty.isConstOf `Real || ty.isConstOf `Nat then
      let tag := s!"{n}:{ty}"
      unless (← names.get).contains tag do names.modify (·.push tag)
      if [`η, `η₀, `ρ, `ρ₀, `δ, `ζ, `σ, `θ, `β, `ε, `ε₀, `ξ, `K, `k].contains n then
        requireThat (ty.isConstOf `Real) s!"Non-real scale in {decl}: {tag}"
  body.forEach fun e => do
    match e with
    | .forallE n d _ _ | .lam n d _ _ => record n d
    | _ => pure ()
  let xs ← names.get
  unless xs.isEmpty do IO.println s!"scalar domains {decl} {xs}"

/-- Check all shared mathematical definitions including the return order and norm. -/
def compareDef (a b : Environment) (n : Name) : IO Unit := do
  let l ← declaration a n
  let r ← declaration b n
  requireThat (l.isDefinition && r.isDefinition && l.type == r.type)
    s!"Definition or type mismatch {n}"
  let some u := l.value? | throw <| IO.userError s!"No definition body {n}"
  let some v := r.value? | throw <| IO.userError s!"No definition body {n}"
  requireThat (u == v) s!"Elaborated value mismatch {n}"
  checkBody a l
  checkBody b r
  IO.println s!"identical definition {n} in {← origin a n} and {← origin b n}"
  if Name.isPrefixOf `DH5 n then scalarBinders n u

def common : List Name :=
  [`I41.det2, `I41.QuadField.toFin, `I41.QuadField.toEuclid, `I41.QuadField.eval,
   `I41.IsIntegralCurveOn, `I41.IsPeriodicOrbit, `I41.IsMinimalPeriodParam,
   `I41.IsLimitCycle, `I41.IsFirstReturnMap, `I41.returnMultiplicity, `I41.floquetMultiplier,
   `I41.limitCycleMultiplicity, `I41.totalLimitCycleMultiplicity, `I41.IsHyperbolic,
   `I41.IsAttracting, `I41.IsRepelling, `I41.cycleMultiplicityIn]

def inspect (mode path targets : String) : IO Unit := do
  requireThat (mode == "paper" || mode == "smoke") "Choose smoke or paper"
  let smoke := mode == "smoke"
  let ch := if smoke then `Smoke.Challenge else `Challenge
  let sol := if smoke then `Smoke.Solution else `Solution
  let out ← IO.FS.Handle.mk path .write
  let a ← importModules #[{ module := ch }] {}
  closure out "challenge" a
  -- The standalone root can contain a Smoke/ directory with no Solution.
  -- Remove that root before opening the implementation in a new environment.
  let _ :: projectPath ← searchPathRef.get | throw <| IO.userError "Empty Lean path"
  searchPathRef.set projectPath
  let b ← importModules #[{ module := sol }] {}
  closure out "solution" b
  out.flush
  requireThat ((b.getModuleIdx? ch).isNone && (b.getModuleIdx? `Challenge).isNone)
    "Statement holes imported into the implementation"
  for n in common do compareDef a b n
  if smoke then
    let n := `DH5Smoke.interfaces
    let c ← declaration a n
    let d ← declaration b n
    requireThat (c.isTheorem && d.isTheorem && c.type == d.type) "Small theorem mismatch"
    checkBody b d
    IO.println "Small theorem types agree and solution body checks"
  else
    for n in a.header.moduleData[(a.getModuleIdx? ch).get!.toNat]!.constNames do
      if Name.isPrefixOf `DH5 n then
        let c ← declaration a n
        if c.isDefinition && !n.isInternal then
          compareDef a b n
    for row in (← IO.FS.lines targets) do
      let [target, prop, _] := row.splitOn "\t"
        | throw <| IO.userError "Bad target row"
      let t := target.toName
      let p := prop.toName
      let c ← declaration a t
      let d ← declaration b p
      requireThat (c.isTheorem && c.type == mkConst p && (← origin a t) == ch)
        s!"Challenge target drift {t}"
      requireThat (d.isDefinition && d.type == mkSort .zero && (← origin b p) == `Statement)
        s!"Statement goal drift {p}"
      requireThat ((b.find? t).isNone) s!"Review shell contains a proof target {t}"
      IO.println s!"expected open target {t} : {p} absent from Solution"
  IO.println "OK independent environment audit"

end DH5Audit

public def main (args : List String) : IO Unit := do
  let [mode, path, targets] := args
    | throw <| IO.userError "Usage: lean --run Audit.lean <mode> <module-data> <targets>"
  initSearchPath (← findSysroot)
  DH5Audit.inspect mode path targets
