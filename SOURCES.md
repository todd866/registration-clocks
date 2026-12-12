# Sources and attribution

## Primary article and data

- Yamnath Poudel, Sailza Sailza and Paolo Grigolini (2026). [Meditation-induced coherence and perennial aging](https://doi.org/10.3389/fnetp.2026.1948000). *Frontiers in Network Physiology*. The [article](https://www.frontiersin.org/journals/network-physiology/articles/10.3389/fnetp.2026.1948000/full) is open access under [CC BY](https://creativecommons.org/licenses/by/4.0/). The authors retain attribution for Figure 9 and the numerical values reported in the article. The CSV is a new transcription of plot positions to hundredths. Its analyses and the synthetic diagrams are independent work.
- C.-K. Peng, J. E. Mietus, Y. Liu, G. Khalsa, P. S. Douglas, H. Benson and A. L. Goldberger (1999). [Exaggerated heart rate oscillations during two meditation techniques](https://doi.org/10.1016/S0167-5273%2899%2900066-2). [Heart Rate Oscillations during Meditation, v1.0.0](https://physionet.org/content/meditation/1.0.0/) on PhysioNet, [dataset DOI](https://doi.org/10.13026/C2B880), [ODC Attribution 1.0](https://opendatacommons.org/licenses/by/1-0/). The optional reanalysis uses Chi timings and heart rates. The repository contains derived statistics and a subset of the published file checksums, without raw records. See also [Goldberger et al. (2000), PhysioBank, PhysioToolkit, and PhysioNet](https://doi.org/10.1161/01.CIR.101.23.e215).

## Theoretical context

- J. Bowles, M. T. Quintino and N. Brunner (2014), [Certifying the dimension of classical and quantum systems in a prepare-and-measure scenario with independent devices](https://doi.org/10.1103/PhysRevLett.112.140407), [preprint](https://arxiv.org/abs/1311.1525). Prior work on dimension witnesses with controlled preparations and measurements. The [timing experiment](docs/timing-echo.md) specifies its own classical factorisation assumptions.
- [Stanford CS229 notes, sample complexity](https://cs229.stanford.edu/main_notes.pdf#page=127), for the Bernoulli Hoeffding inequality and union bound. Michael Taylor, [Borsuk’s Theorem, Corollary 1.4](https://mtaylor.web.unc.edu/wp-content/uploads/sites/16915/2021/11/borsuk.pdf#page=1), for the opposite-point theorem used in the boundary test.

- M. D. Penrose and A. Sudbury, [Exact and approximate results for deposition and annihilation processes on graphs](https://arxiv.org/abs/math/0503519), and E. Abad, [On-lattice coalescence and annihilation of immobile reactants in loopless lattices and beyond](https://doi.org/10.1103/PhysRevE.70.031110). The loss process in [the local model](docs/local-clock.md) belongs to this family. The reporting and recovery rules are part of our construction.

- Nathanaël Berestycki, [Recent Progress in Coalescent Theory](https://homepage.univie.ac.at/nathanael.berestycki/wp-content/uploads/2022/05/rp3.pdf), proof of Theorem 2.9. The pooled pairwise competition and report rates match the coalescence and mutation rates up to time rescaling through the first report.

- [Allegrini et al. (2003)](https://doi.org/10.1103/PhysRevE.68.056123). Generalized master equation via aging continuous-time random walks. The [preprint](https://arxiv.org/pdf/cond-mat/0304506#page=3) gives the two-state conventions in Eqs. 7–9.
- [Allegrini et al. (2005)](https://doi.org/10.1103/PhysRevE.71.066109). Correlation function and generalized master equation of arbitrary age. [Equation 20](https://arxiv.org/pdf/cond-mat/0409600#page=5) gives the geometric transform from latent renewals to visible sign changes. This prior result is central to the comparison.
- [Allegrini, Barbi, Grigolini and Paradisi (2006)](https://doi.org/10.1103/PhysRevE.73.046136). Renewal and modulation can have equal marginal waiting laws and different dynamics. The [adjacent-gap contrast](docs/recovery.md) is a separate diagnostic.
- [Boettcher, Robe & Sibani (2018)](https://doi.org/10.1103/PhysRevE.98.020602), [preprint](https://arxiv.org/abs/1803.06580). Aging under logarithmic Poisson statistics versus a renewal description. This comparison motivates [the two network geometries](docs/relay.md).
- [Zare and Grigolini (2012)](https://doi.org/10.1103/PhysRevE.86.051918). Cooperation in neural systems, bridging complexity and periodicity.
- [Schulz, Barkai and Metzler (2014)](https://doi.org/10.1103/PhysRevX.4.011028). Aging renewal theory and application to random walks.
- [Mahmoodi et al. (2023)](https://doi.org/10.1038/s41598-023-38622-8). Measurements of evolving scaling across physiological channels.
- [Todd (2025)](https://doi.org/10.1016/j.biosystems.2025.105632) on inaccessible timings, [Todd (2026)](https://doi.org/10.1016/j.biosystems.2026.105704) on high-dimensional coherence, [Todd (2026)](https://doi.org/10.1016/j.biosystems.2026.105755) on coordination depth, and [Todd (2026)](https://doi.org/10.1007/s11023-026-09801-z) on testing a proposed controller by intervention.
- The interpolation argument in Pulse.lean uses classical [Cauchy matrix](https://mathworld.wolfram.com/CauchyMatrix.html) nonsingularity. Gamma mixing is standard in [frailty models](https://pmc.ncbi.nlm.nih.gov/articles/PMC7534210/).

This repository is an independent research companion. The cited authors have not been asked to endorse its interpretations. No priority is claimed for the renewal identities.
