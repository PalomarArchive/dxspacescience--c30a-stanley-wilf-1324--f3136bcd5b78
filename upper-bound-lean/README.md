# Av1324C30aUB: Unconditional Upper Bound `|Av_n(1324)| <= C * (1027341 / 78125)^n`

This directory contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving `solution : Av1324C30aUB.TargetStatement`: there exists a constant $C > 0$ (explicitly witnessed by $C = 1170$ in `C30a.Main`) such that for every $n \in \mathbb{N}$,

$$|\operatorname{Av}_n(1324)| \le C \cdot \left(\frac{1027341}{78125}\right)^n,$$

where $1027341 / 78125 = 13.14996480 < 13.15$. The proof is completely unconditional from Mathlib's native `Equiv.Perm (Fin n)` definition—including a formal proof from first principles of the exact domino enumeration formula—and uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Mathematical Background & Comparison with Prior Literature

Let $\operatorname{Av}_n(1324)$ denote the set of permutations $\sigma \in S_n$ containing no indices $i < j < k < l$ with $\sigma(i) < \sigma(k) < \sigma(j) < \sigma(l)$. Constant `30a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/30a.html) is the Stanley–Wilf growth constant $\operatorname{gr}(\operatorname{Av}(1324)) = \lim_{n \to \infty} |\operatorname{Av}_n(1324)|^{1/n}$:

- **Upper bounds**: Bóna (2004, $288$), Claesson–Jelínek–Steingrímsson (2012, $16$), Bóna (2014, $13.93$; 2015, $13.74$), **Bevan, Brignall, Elvey Price, and Pantone (2020)** (cited as `[BBEPP2017]` after the 2017 preprint [arXiv:1711.10325](https://arxiv.org/abs/1711.10325), published in *Eur. J. Combin.* 2020, [doi:10.1016/j.ejc.2020.103115](https://doi.org/10.1016/j.ejc.2020.103115); $13.5$ via red/blue domino decomposition and exact domino enumeration), and **Brignall (2026)** (`[Bri2026]`, [arXiv:2610.02535](https://arxiv.org/abs/2610.02535), preprint reporting the unstarred upper bound $13.167248$ via shuffle automata on dominoes). Tighter unrefereed starred candidates on `constants/30a.md` include `[Iqb2026t]` ($< 13.12447^*$), `[Fra2026d]` ($13.080539616^*$), `[Gu2026]` ($12.994^*$), and `[Kaw2026-30a]` ($64657/5000 = 12.9314^*$).
- **Selected lower bounds**: Bevan–Brignall–Elvey Price–Pantone (2020, $10.271012$) and **Norton (2026)** (`[N2026]`, [arXiv:2608.20292](https://arxiv.org/abs/2608.20292), preprint reporting the unstarred lower bound $10.412263$); unrefereed starred lower-bound candidates on `constants/30a.md` reach $21451/2000 = 10.7255^*$ (`[Kaw2026-30a]`).

Adapting the domino structural decomposition and the exact domino enumeration formula of Bevan et al. (2020) (Theorem 2 in the accepted manuscript, `[BBEPP2017]`) — formalized from first principles in Lean — and following the domino-interleaving upper-bound direction of `[Bri2026]`, this formalization uses injective isolated-point deletion (weighted by $\alpha = 117/100$) paired with an $8{,}192$-state exact-integer supermartingale of lookback window length $L = 6$ to prove the uniform counting bound $\lvert\operatorname{Av}_n(1324)\rvert \le 1170 \cdot (1027341 / 78125)^n$, implying $\operatorname{gr}(\operatorname{Av}(1324)) \le 1027341 / 78125 = 13.14996480 < 13.15$ upon taking $n$-th roots.

## Proof Architecture

The Lean project comprises 21 `.lean` files (`Solution.lean` imports `C30a.Defs` and `C30a.Main`, never `Challenge.lean`; `AxiomAudit.lean` verifies standard-axiom usage; several modules include cross-module private `import` edges solely to throttle parallel `lake build` peak memory) organized into six stages:

1. **Raney's Cyclic Shift Lemma & Ternary Series (`C30a.Raney`)**:
   Proves Raney's cyclic shift lemma on lattice walks (`raney_card_mul`), convolution and last-step bijections for ternary walks, the formal power-series functional equation $T = 1 + X T^3$ (`ternarySeries_eq`), and exact extraction of the coefficients of $2T^3 - T^4$ (`coeff_two_T3_sub_T4`).
2. **Bivariate Domino Recurrences (`C30a.DominoRecur`)**:
   Constructs the leftmost-blue insertion/deletion bijection (`insertBlueLeft` / `deleteBlueLeft`) and leftmost-red split/merge bijection (`mergeRed`) on dominoes. These bijections yield exact `Polynomial ℚ` recurrences (`dominoGPoly_succ`, `dominoPoly_succ_eq`) indexed by domino size, where polynomial exponents track the valid non-top insertion heights for a leftmost blue point and the insertion rank governs the shift.
3. **Unconditional Exact Domino Enumeration (`C30a.DominoEnum`)**:
   Solves the bivariate catalytic functional equation in `PowerSeries ℚ` at $W = 1 + V$, formally differentiates the finite polynomial recurrences to prove both $\Delta = 0$ and $\partial_w \Delta = 0$, applies an exact polynomial Bézout elimination identity to obtain $E(c_0) = 0$, and proves uniqueness against $2T^3 - T^4$ to establish `card_domino_exact`: $|\mathcal{D}_m| = \frac{2(3m+3)!}{(m+2)!(2m+3)!}$ for all $m \in \mathbb{N}$ unconditionally.
4. **Bottom-to-Top Greedy Coloring & `NO(CB)` Injection (`C30a.GreedyColoring`)**:
   Defines bottom-to-top greedy red/blue coloring on $\sigma \in \operatorname{Av}_n(1324)$, proving red avoids `132`, blue avoids `213`, no red point lies northeast of a blue point, and the map into dominoes paired with `CB`-avoiding interleavings is injective (`card_av1324_le_sum_domino`).
5. **Injective Isolated-Point Deletion (`C30a.IsolatedDomino`)**:
   Relates `AA` and `DD` occurrences to isolated points and constructs an injective deletion map sending a domino and a chosen subset of isolated points to the smaller domino, the deleted positions, and the red subset among them (accounting for the binomial position factor and the factor of $2$ per deleted point). Combining this injection with `card_domino_exact` and the binomial theorem yields $\sum_{D \in \mathcal{D}_n} (117/100)^{|I(D)|} \le (709/100)^n$ (`sum_domino_alpha_iso_le`).
6. **Lookback-`L = 6` Integer Supermartingale Certificate (`C30a.Supermartingale`, `C30a.CertData0`–`CertData1`, `C30a.CertVerify0`–`CertVerify7`, `C30a.Main`, `Solution.lean`, `AxiomAudit.lean`)**:
   Verifies all $8{,}192$ exact-integer supermartingale inequalities (indexed by a finite-memory lookback window of length $L = 6$) ($\alpha = 117/100$, $\lambda = 185472/100000$) across 8 balanced verification shards, combining $(185472 / 100000) \cdot (709 / 100) = 1027341 / 78125$ with explicit prefactor $C = (10^9 / 10^6) \cdot (117 / 100) = 1170$ (potential ceiling divided by `CERT_SCALE`, times $\alpha$) to conclude `Av1324C30aUB.main_theorem` and `solution`.

### Arithmetic and Tactics

All $8{,}192$ exact-integer supermartingale state inequalities in `CertVerify0`–`CertVerify7` are verified inside the Lean 4.36.0 kernel using `decide` (without `native_decide`); bijective, generating-function, algebraic, and rational-bound proofs use `omega`, `simp`, `ring`, `positivity`, `norm_num`, `linarith`, `nlinarith`, and `field_simp`.

## Scope & Limitations

- `Solution.lean` proves the existential bound `∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |Av_n(1324)| ≤ C * (1027341 / 78125)^n` unconditionally (explicitly witnessed by $C = 1170$ in `C30a.Main`) with no unproved literature results assumed, under standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The growth-rate bound $\operatorname{gr}(\operatorname{Av}(1324)) \le 1027341 / 78125$ follows by taking $n$-th roots; existence of the Stanley–Wilf limit is not formalized.
- Offline numerical search for the $8{,}192$-state integer potential vector lies outside Lean; every state inequality and algebraic/combinatorial proof step is checked inside Lean 4.36.0.
- The upper bound $1027341 / 78125 = 13.14996480$ remains above known lower bounds ($10.412263$ unstarred; starred candidates up to $10.7255^*$) and does not determine the exact Stanley–Wilf growth rate of $\operatorname{Av}(1324)$.

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
