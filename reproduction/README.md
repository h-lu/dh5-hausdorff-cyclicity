# The Hausdorff cyclicity of DH₅ is two

本包包含可独立编译的英文论文和补充符号核验。主文件为 `manuscript/dh5.tex`，文献表随源码提供。四幅图由 `manuscript/figures/` 下的 TikZ 源码绘制。编译与代数核验均可离线进行。

## 阅读顺序

第 1 节给出计数定义和定理 A、B。先读第 2 节的命题 2.2、2.4 和第 3 节，就能看到两个局部估计怎样排除第三条环。第 4 至 8 节证明这两个估计，附录证明相位投影引理。第 9 节给出达到环数上界和角宽对数上界的构造。若想先看共存如何发生，可先读第 9 节的式 (9.1) 至 (9.3) 和第 9.2 节。

只计在紧化平面中逐条逼近整幅图形的环。“标记周期轨道”指包围延拓源点的周期轨道。命题 2.2 证明了这个判据与整幅图形的逼近在所述小邻域内等价。第 9.2 节列出四个截面上的首返映射。构造中只有正相位差对应实际返回，零处是位移的连续延拓。

相关文献及计数口径见[文献定位](verification/sources.md)。第 9.3 节进一步核对了双环实例与文献 [5] 的交集。反转时间并换坐标后，这些实例满足该预印本[式 (8.1)](https://hexagonmath.org/pdf/2612.01431v1#page=189) 和[式 (9.1)](https://hexagonmath.org/pdf/2612.01431v1#page=207) 的条件，因而在其[命题 9.9](https://hexagonmath.org/pdf/2612.01431v1#page=225) 所述含重数上界的范围内。该比较限于文中指定的实例。本文独立证明全系数邻域内的整幅图形计数、固定解析路径的限制和速度旋转角宽的对数渐近率。第 8 节末另行比较了单实方向下[命题 6.9](https://hexagonmath.org/pdf/2612.01431v1#page=131) 和[命题 7.19](https://hexagonmath.org/pdf/2612.01431v1#page=188) 的适用范围。

## 从解压后的 dh5 目录复现

环境需要 Python 3.10 或更高版本、SymPy、pdfLaTeX，以及 amsart、amsfonts、mathtools、Latin Modern、microtype、PGF/TikZ 和 hyperref 等常用 TeX 包。本次使用 Python 3.14.4、SymPy 1.14.0 和 TeX Live 2025/Debian 的 pdfTeX 1.40.28。

```bash
sha256sum --quiet -c SOURCE.sha256
python3 -B reproduce.py rebuilt
python3 -B check_charts.py
```

输出目录须为空或尚不存在。脚本在临时目录重算等式并与随附清单比对，再分别向两个空目录复制 16 个 TeX 输入文件。每份关闭 shell escape 编译三遍，检查输入记录、交叉引用稳定性、末遍警告和溢出，要求两个 PDF 逐字节相同。结果写入 `rebuilt/dh5.pdf` 和 `rebuilt/identities.json`，同时打印 SHA-256。脚本固定构建时间。跨 TeX 或字体版本时，PDF 字节可能不同。

只编译论文可在 `manuscript/` 内运行三次 `pdflatex -no-shell-escape -halt-on-error dh5.tex`。单独复算主证明中的等式可在包根目录运行 `python3 -B verification/check_identities.py`。

## 核验边界

`verification/check_identities.py` 直接构造符号表达式、求导、通分并检验差的分子为零，拒绝浮点常数。清单按标量分量计数，共 128 项。检查包括方向三次式、直线不变性、式 (5.3) 的变分、式 (6.6) 和 (6.8) 的消去、式 (7.5) 至 (7.6) 的换元、式 (8.10) 的导数、式 (9.3) 的幂指数及七参数展开的满秩性。清单只记录通过的等式名称，重算时不读取清单来生成等式。

脚本中 `exterior_cubic` 的缩放比 `h` 对应第 6 节的 `h_*`。在 `comparison_derivatives` 关于式 (8.10) 的注释里，`X,Y` 依次对应第 7、8 节的两侧相位 `s_+,s_-`。第 2 节的 `X,Y` 仍是平面坐标。

`check_charts.py` 单独复算 27 项与文献 [5] 对照用的等式，包括第 9.3 节仿射变换、反时方程、零散度线上的两个多项式和第 8 节末的带权散度。对极限系数，先约去有理式中的公因子，再检查特化点的分母并代入。脚本逐项输出结果，不写入上述 128 项清单。

这些检查不判定一般分母的符号、渐近估计的一致性、轨道存在性或计数结论。相应论证全在论文中。无需轨道采样、外部上界或其他研究目录。
