# How many item counts certify bundle choice? Another proof of transitive rationalizability

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Zenodo DOI](https://doi.org/10.5281/zenodo.25753820)

Another proof for the known [Alva question, author p. 3](https://samsonalva.com/WARP.pdf#page=3), not a first solution. For single-valued choice on every subset of any nonempty item set, unique-greatest transitive rationalization is equivalent to this test for every finite list of menus and every integer k ≥ 0: if fewer than 2^k distinct bundles win, any feasible replacements preserving joint counts through order k must leave each row unchanged. Unlike [jet-private-bundles-crown-width](https://github.com/zianyan233/jet-private-bundles-crown-width), the proof uses signed frequencies and binary marginal support. For n,D ≥ 1, among transitively rationalizable rules on n items with at most D different winning bundles, the sharp worst-case interaction degree is min(n, 1 + floor(log₂ D)).

对已知的 [Alva 问题，作者稿第3页](https://samsonalva.com/WARP.pdf#page=3) 给出另一证明，并非首解。任意非空物品集的所有子菜单上，单值选择具有唯一最大元意义下的传递理性化，当且仅当对每个整数 k≥0 和任何有限记录，若不同赢家少于 2^k 种，保持至 k 阶物品联合计数的逐行可行替换必不改变任何行。区别于 [jet-private-bundles-crown-width](https://github.com/zianyan233/jet-private-bundles-crown-width)，本稿使用带符号频数与二元边际支撑。对 n,D≥1，在 n 项、至多 D 种赢家的传递可理性化规则中，最坏情形所需交互次数恰为 min(n, 1 + floor(log₂ D))。

## Verification

Lean 4.36.0, Std only, eight axiom reports. Theorem 1 in both directions for arbitrary item types, integer recovery, and reflexivity and antisymmetry of the constructed relation. Real weights, linear extension and the sharp interaction degree (Theorem 3) are paper arguments. Independent exact checks on three-item rules and 36 parity examples. TeX is built separately.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Samson Alva · Journal of Economic Theory 173 (2018), 320–333](https://doi.org/10.1016/j.jet.2017.11.007)
- [Alva, author version p. 3, unnumbered question before Related Literature; model pp. 5 and 7](https://samsonalva.com/WARP.pdf#page=3)
- [Yi-You Yang · Rationalizable choice functions · Games and Economic Behavior 123 (2020), 120–126](https://doi.org/10.1016/j.geb.2020.07.003)
- [Same question, different proof · jet-private-bundles-crown-width](https://github.com/zianyan233/jet-private-bundles-crown-width)
- [Thomas Kahle · Neighborliness of Marginal Polytopes, Lemma 9](https://arxiv.org/pdf/0809.0786#page=4)
- [Gonczarowski, Kominers & Shorrer · Theoretical Economics 20 (2025), §3, Theorem 3](https://doi.org/10.3982/TE5878)
- [Kahle · Erratum to Neighborliness of marginal polytopes (2012)](https://doi.org/10.1007/s13366-011-0020-3)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
