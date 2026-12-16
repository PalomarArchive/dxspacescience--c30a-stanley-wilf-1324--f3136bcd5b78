# Growth Rate of 1324-Avoiding Permutations (`C_30a <= 1027341/78125`)

Self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving

$$|\operatorname{Av}_n(1324)| \le C \cdot \left(\frac{1027341}{78125}\right)^n \qquad (\forall n \in \mathbb{N})$$

with explicit constant $C = 1170$, establishing $\operatorname{gr}(\operatorname{Av}(1324)) \le 1027341/78125 = 13.14996480 < 13.15$ (constant `30a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/30a.html)) directly on Mathlib's `Equiv.Perm (Fin n)` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contents

| Directory | Bound | Main Theorem | Comparator Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $\lvert\operatorname{Av}_n(1324)\rvert \le C \cdot (1027341 / 78125)^n$ ($13.14996480 < 13.15$, $C = 1170$) | `solution` | `upper-bound-lean/comparator.json` |

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for mathematical background, comparison with prior literature, full proof architecture, scope, and build instructions.

## Building

```bash
cd upper-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
