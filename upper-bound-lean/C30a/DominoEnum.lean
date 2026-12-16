module

public import C30a.Raney
public import C30a.DominoRecur
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
import C30a.CertData1

@[expose] public section


namespace Av1324C30aUB

open Polynomial

lemma ps_coeff_mul_range (n : ℕ) (A B : PowerSeries ℚ) :
    PowerSeries.coeff n (A * B) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i A * PowerSeries.coeff (n - i) B := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B) n

lemma ps_coeff_zero_mul (A B : PowerSeries ℚ) :
    PowerSeries.coeff 0 (A * B) = PowerSeries.coeff 0 A * PowerSeries.coeff 0 B := by
  rw [ps_coeff_mul_range]; simp

lemma ps_coeff_one_mul (A B : PowerSeries ℚ) :
    PowerSeries.coeff 1 (A * B) =
      PowerSeries.coeff 0 A * PowerSeries.coeff 1 B + PowerSeries.coeff 1 A * PowerSeries.coeff 0 B := by
  rw [ps_coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; simp

noncomputable def evalSeries (P : ℕ → Polynomial ℚ) (W : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (Polynomial.aeval W (P k))

lemma coeff_evalSeries (P : ℕ → Polynomial ℚ) (W : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (evalSeries P W) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (Polynomial.aeval W (P k)) :=
  PowerSeries.coeff_mk n _

lemma evalSeries_add (P Q : ℕ → Polynomial ℚ) (W : PowerSeries ℚ) :
    evalSeries (fun k => P k + Q k) W = evalSeries P W + evalSeries Q W := by
  ext n
  simp only [coeff_evalSeries, map_add, Finset.sum_add_distrib]

lemma evalSeries_sub (P Q : ℕ → Polynomial ℚ) (W : PowerSeries ℚ) :
    evalSeries (fun k => P k - Q k) W = evalSeries P W - evalSeries Q W := by
  ext n
  simp only [coeff_evalSeries, map_sub, Finset.sum_sub_distrib]

lemma evalSeries_const_mul (q : Polynomial ℚ) (P : ℕ → Polynomial ℚ) (W : PowerSeries ℚ) :
    evalSeries (fun k => q * P k) W = Polynomial.aeval W q * evalSeries P W := by
  ext n
  rw [coeff_evalSeries, ps_coeff_mul_range]
  simp_rw [map_mul, ps_coeff_mul_range, coeff_evalSeries, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩
  · intro x₁ _ x₂ _ h
    exact Sigma.ext (congrArg Sigma.snd h) (heq_of_eq (congrArg Sigma.fst h))
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2
    exact ⟨⟨y.2, y.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩, rfl⟩
  · intro x _
    dsimp only; rw [Nat.sub_right_comm]

lemma evalSeries_shift (P : ℕ → Polynomial ℚ) (W : PowerSeries ℚ) :
    evalSeries P W = Polynomial.aeval W (P 0) + PowerSeries.X * evalSeries (fun k => P (k + 1)) W := by
  ext n
  cases n with
  | zero =>
    simp [coeff_evalSeries]
  | succ n =>
    rw [coeff_evalSeries, map_add, PowerSeries.coeff_succ_X_mul, coeff_evalSeries,
        Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]

lemma evalSeries_C (c : ℕ → ℚ) (W : PowerSeries ℚ) :
    evalSeries (fun k => Polynomial.C (c k)) W = PowerSeries.mk c := by
  ext n
  rw [coeff_evalSeries, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single n]
  · simp [Polynomial.aeval_C]
  · intro k hk hne
    have hpos : n - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    simp [Polynomial.aeval_C, PowerSeries.coeff_C, hpos]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))

lemma evalSeries_cauchy (P Q : ℕ → Polynomial ℚ) (W : PowerSeries ℚ) :
    evalSeries (fun n => ∑ i ∈ Finset.range (n + 1), P i * Q (n - i)) W =
      evalSeries P W * evalSeries Q W := by
  ext n
  rw [coeff_evalSeries, ps_coeff_mul_range]
  simp_rw [map_sum, map_mul, ps_coeff_mul_range, coeff_evalSeries, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => ⟨⟨x.1.2 + x.2, x.1.2⟩, x.1.1 - x.1.2⟩)
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨h12, h3⟩
    rcases Finset.mem_sigma.mp h12 with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2 h3
    exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩,
      Finset.mem_range.mpr (by dsimp only; omega)⟩
  · intro x₁ hx₁ x₂ hx₂ h
    rcases Finset.mem_sigma.mp hx₁ with ⟨h1a, _⟩
    rcases Finset.mem_sigma.mp h1a with ⟨_, h2a⟩
    rcases Finset.mem_sigma.mp hx₂ with ⟨h1b, _⟩
    rcases Finset.mem_sigma.mp h1b with ⟨_, h2b⟩
    rw [Finset.mem_range] at h2a h2b
    have hf := congrArg Sigma.fst h
    have hs := congrArg Sigma.snd h
    have h_ia : x₁.1.2 + x₁.2 = x₂.1.2 + x₂.2 := congrArg Sigma.fst hf
    have h_i : x₁.1.2 = x₂.1.2 := congrArg Sigma.snd hf
    have h_ki : x₁.1.1 - x₁.1.2 = x₂.1.1 - x₂.1.2 := hs
    rcases x₁ with ⟨⟨k1, i1⟩, a1⟩
    rcases x₂ with ⟨⟨k2, i2⟩, a2⟩
    dsimp only at h_ia h_i h_ki h2a h2b
    have hk : k1 = k2 := by omega
    have ha : a1 = a2 := by omega
    subst hk; subst h_i; subst ha; rfl
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨h12, h3⟩
    rcases Finset.mem_sigma.mp h12 with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2 h3
    refine ⟨⟨⟨y.1.2 + y.2, y.1.2⟩, y.1.1 - y.1.2⟩, ?_, ?_⟩
    · exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩,
        Finset.mem_range.mpr (by dsimp only; omega)⟩
    · rcases y with ⟨⟨r, i⟩, j⟩
      dsimp only at h1 h2 h3 ⊢
      congr 1
      · congr 1; omega
      · omega
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨h12, h3⟩
    rcases Finset.mem_sigma.mp h12 with ⟨h1, h2⟩
    rw [Finset.mem_range] at h1 h2 h3
    dsimp only
    have e1 : x.1.2 + x.2 - x.1.2 = x.2 := by omega
    have e2 : n - (x.1.2 + x.2) - (x.1.1 - x.1.2) = n - x.1.1 - x.2 := by omega
    rw [e1, e2]

lemma coeff_mul_eq_of_le {A₁ A₂ B₁ B₂ : PowerSeries ℚ} (m : ℕ)
    (hA : ∀ j ≤ m, PowerSeries.coeff j A₁ = PowerSeries.coeff j A₂)
    (hB : ∀ j ≤ m, PowerSeries.coeff j B₁ = PowerSeries.coeff j B₂) :
    ∀ j ≤ m, PowerSeries.coeff j (A₁ * B₁) = PowerSeries.coeff j (A₂ * B₂) := by
  intro j hj
  rw [ps_coeff_mul_range, ps_coeff_mul_range]
  apply Finset.sum_congr rfl; intro i hi
  have hi_le : i ≤ m := by have := Finset.mem_range.mp hi; omega
  have hj_le : j - i ≤ m := by omega
  rw [hA i hi_le, hB (j - i) hj_le]

lemma coeff_pow_eq_of_le {W₁ W₂ : PowerSeries ℚ} (m : ℕ)
    (hW : ∀ j ≤ m, PowerSeries.coeff j W₁ = PowerSeries.coeff j W₂) (d : ℕ) :
    ∀ j ≤ m, PowerSeries.coeff j (W₁ ^ d) = PowerSeries.coeff j (W₂ ^ d) := by
  induction d with
  | zero => intro j _; simp
  | succ d ih =>
    intro j hj
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_le m ih hW j hj

lemma coeff_aeval_eq_of_le {W₁ W₂ : PowerSeries ℚ} (m : ℕ)
    (hW : ∀ j ≤ m, PowerSeries.coeff j W₁ = PowerSeries.coeff j W₂) (p : Polynomial ℚ) :
    ∀ j ≤ m, PowerSeries.coeff j (Polynomial.aeval W₁ p) = PowerSeries.coeff j (Polynomial.aeval W₂ p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro j hj; simp only [map_add, ihp j hj, ihq j hj]
  | monomial d a =>
    intro j hj
    simp only [Polynomial.aeval_monomial]
    exact coeff_mul_eq_of_le m (fun _ _ => rfl) (coeff_pow_eq_of_le m hW d) j hj

lemma coeff_evalSeries_eq_of_le (P : ℕ → Polynomial ℚ) {W₁ W₂ : PowerSeries ℚ} (m : ℕ)
    (hW : ∀ j ≤ m, PowerSeries.coeff j W₁ = PowerSeries.coeff j W₂) :
    ∀ j ≤ m, PowerSeries.coeff j (evalSeries P W₁) = PowerSeries.coeff j (evalSeries P W₂) := by
  intro j hj
  rw [coeff_evalSeries, coeff_evalSeries]
  apply Finset.sum_congr rfl; intro k _
  exact coeff_aeval_eq_of_le m hW (P k) (j - k) (by omega)

lemma eq_zero_of_mul_eq_zero_at {A B : PowerSeries ℚ} (d : ℕ)
    (hzero : ∀ j < d, PowerSeries.coeff j A = 0)
    (hne : PowerSeries.coeff d A ≠ 0)
    (hmul : A * B = 0) : B = 0 := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h0 : PowerSeries.coeff (d + n) (A * B) = 0 := by rw [hmul]; simp
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)] at h0
    have hsingle : ∑ i ∈ Finset.range (d + n + 1),
        PowerSeries.coeff i A * PowerSeries.coeff (d + n - i) B =
        PowerSeries.coeff d A * PowerSeries.coeff n B := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro i hi hne_d
        by_cases hlt : i < d
        · rw [hzero i hlt, zero_mul]
        · have hsub_lt : d + n - i < n := by have := Finset.mem_range.mp hi; omega
          rw [ih _ hsub_lt, map_zero, mul_zero]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    rw [hsingle] at h0
    exact (mul_eq_zero.mp h0).resolve_left hne

noncomputable def dominoCountSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (dominoPoly n).eval 1)

lemma coeff_dominoCountSeries_zero : PowerSeries.coeff 0 dominoCountSeries = 1 := by
  simp [dominoCountSeries, dominoPoly_zero]

lemma domino_series_equations (W : PowerSeries ℚ) :
    let z : PowerSeries ℚ := PowerSeries.X
    let c0 := dominoCountSeries
    let F := evalSeries dominoPoly W
    let G := evalSeries dominoGPoly W
    let Fp := evalSeries (fun k => Polynomial.derivative (dominoPoly k)) W
    let Gp := evalSeries (fun k => Polynomial.derivative (dominoGPoly k)) W
    (1 - z * F) * G = 1 ∧
    (W - 1) * (F - G) = z * W * (W * F - c0) ∧
    (1 - z * F) * Gp = z * Fp * G ∧
    (F - G) + (W - 1) * (Fp - Gp) = z * (2 * W * F - c0 + W ^ 2 * Fp) := by
  intro z c0 F G Fp Gp
  have hG_eq : G = 1 + z * (F * G) := by
    have h1 := evalSeries_shift dominoGPoly W
    have h2 : evalSeries (fun k => dominoGPoly (k + 1)) W = F * G := by
      rw [show (fun k => dominoGPoly (k + 1)) = (fun k => ∑ i ∈ Finset.range (k + 1), dominoPoly i * dominoGPoly (k - i))
          from funext dominoGPoly_succ]
      exact evalSeries_cauchy dominoPoly dominoGPoly W
    rw [dominoGPoly_zero, map_one, h2] at h1
    exact h1
  have h1 : (1 - z * F) * G = 1 := by linear_combination hG_eq
  have hFG_shift : F - G = z * evalSeries (fun k => dominoPoly (k + 1) - dominoGPoly (k + 1)) W := by
    have hF := evalSeries_shift dominoPoly W
    have hG := evalSeries_shift dominoGPoly W
    rw [dominoPoly_zero, map_one] at hF
    rw [dominoGPoly_zero, map_one] at hG
    rw [evalSeries_sub]; linear_combination hF - hG
  have h2 : (W - 1) * (F - G) = z * W * (W * F - c0) := by
    have hmul : evalSeries (fun k => (X - 1 : Polynomial ℚ) * (dominoPoly (k + 1) - dominoGPoly (k + 1))) W =
        (W - 1) * evalSeries (fun k => dominoPoly (k + 1) - dominoGPoly (k + 1)) W := by
      rw [evalSeries_const_mul]; simp
    have hrhs_fn : (fun k => (X - 1 : Polynomial ℚ) * (dominoPoly (k + 1) - dominoGPoly (k + 1))) =
        (fun k => (X : Polynomial ℚ) * ((X : Polynomial ℚ) * dominoPoly k - Polynomial.C ((dominoPoly k).eval 1))) :=
      funext dominoPoly_succ_eq
    rw [hrhs_fn, evalSeries_const_mul, evalSeries_sub, evalSeries_const_mul, evalSeries_C] at hmul
    simp only [Polynomial.aeval_X] at hmul
    rw [hFG_shift]
    calc (W - 1) * (z * evalSeries (fun k => dominoPoly (k + 1) - dominoGPoly (k + 1)) W)
        = z * ((W - 1) * evalSeries (fun k => dominoPoly (k + 1) - dominoGPoly (k + 1)) W) := by ring
      _ = z * (W * (W * F - c0)) := by rw [← hmul]; rfl
      _ = z * W * (W * F - c0) := by ring
  have hGp_eq : Gp = z * (Fp * G + F * Gp) := by
    have hsh := evalSeries_shift (fun k => Polynomial.derivative (dominoGPoly k)) W
    have h0 : Polynomial.derivative (dominoGPoly 0) = 0 := by rw [dominoGPoly_zero]; simp
    have hrec : ∀ k, Polynomial.derivative (dominoGPoly (k + 1)) =
        (∑ i ∈ Finset.range (k + 1), Polynomial.derivative (dominoPoly i) * dominoGPoly (k - i)) +
        (∑ i ∈ Finset.range (k + 1), dominoPoly i * Polynomial.derivative (dominoGPoly (k - i))) := by
      intro k
      rw [dominoGPoly_succ, map_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Polynomial.derivative_mul]
    rw [h0, map_zero, zero_add] at hsh
    rw [show (fun k => Polynomial.derivative (dominoGPoly (k + 1))) = _ from funext hrec,
        evalSeries_add, evalSeries_cauchy (fun i => Polynomial.derivative (dominoPoly i)) dominoGPoly W,
        evalSeries_cauchy dominoPoly (fun k => Polynomial.derivative (dominoGPoly k)) W] at hsh
    exact hsh
  have h3 : (1 - z * F) * Gp = z * Fp * G := by linear_combination hGp_eq
  have hFpGp_shift : Fp - Gp = z * evalSeries (fun k =>
      Polynomial.derivative (dominoPoly (k + 1)) - Polynomial.derivative (dominoGPoly (k + 1))) W := by
    have hFp := evalSeries_shift (fun k => Polynomial.derivative (dominoPoly k)) W
    have hGp := evalSeries_shift (fun k => Polynomial.derivative (dominoGPoly k)) W
    have h0F : Polynomial.derivative (dominoPoly 0) = 0 := by rw [dominoPoly_zero]; simp
    have h0G : Polynomial.derivative (dominoGPoly 0) = 0 := by rw [dominoGPoly_zero]; simp
    rw [h0F, map_zero, zero_add] at hFp
    rw [h0G, map_zero, zero_add] at hGp
    rw [evalSeries_sub]; linear_combination hFp - hGp
  have h4 : (F - G) + (W - 1) * (Fp - Gp) = z * (2 * W * F - c0 + W ^ 2 * Fp) := by
    have hderiv_rec : ∀ k,
        (dominoPoly (k + 1) - dominoGPoly (k + 1)) +
        (X - 1 : Polynomial ℚ) * (Polynomial.derivative (dominoPoly (k + 1)) - Polynomial.derivative (dominoGPoly (k + 1))) =
        (2 * (X : Polynomial ℚ)) * dominoPoly k - Polynomial.C ((dominoPoly k).eval 1) +
        ((X : Polynomial ℚ) ^ 2) * Polynomial.derivative (dominoPoly k) := by
      intro k
      have hd := congrArg Polynomial.derivative (dominoPoly_succ_eq k)
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_one, sub_zero, one_mul, Polynomial.derivative_C] at hd
      ring_nf at hd ⊢
      linear_combination hd
    have hev := congrArg (fun fn => evalSeries fn W) (funext hderiv_rec)
    rw [evalSeries_add, evalSeries_const_mul, evalSeries_add,
        evalSeries_sub (fun k => (2 * (X : Polynomial ℚ)) * dominoPoly k) (fun k => Polynomial.C ((dominoPoly k).eval 1)) W,
        evalSeries_const_mul, evalSeries_C, evalSeries_const_mul] at hev
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, map_one, map_ofNat] at hev
    rw [hFG_shift, hFpGp_shift]
    calc z * evalSeries (fun k => dominoPoly (k + 1) - dominoGPoly (k + 1)) W +
          (W - 1) * (z * evalSeries (fun k => Polynomial.derivative (dominoPoly (k + 1)) - Polynomial.derivative (dominoGPoly (k + 1))) W)
        = z * (evalSeries (fun k => dominoPoly (k + 1) - dominoGPoly (k + 1)) W +
            (W - 1) * evalSeries (fun k => Polynomial.derivative (dominoPoly (k + 1)) - Polynomial.derivative (dominoGPoly (k + 1))) W) := by ring
      _ = z * (2 * W * F - c0 + W ^ 2 * Fp) := by rw [hev]; rfl
  exact ⟨h1, h2, h3, h4⟩

noncomputable def rhsCore (W : PowerSeries ℚ) : PowerSeries ℚ :=
  W ^ 2 + dominoCountSeries * W * PowerSeries.X -
    2 * (W ^ 2 * PowerSeries.X - (W - 1)) * evalSeries dominoPoly W

lemma coeff_rhsCore_eq_of_le {W₁ W₂ : PowerSeries ℚ} (m : ℕ)
    (hW : ∀ j ≤ m, PowerSeries.coeff j W₁ = PowerSeries.coeff j W₂) :
    ∀ j ≤ m, PowerSeries.coeff j (rhsCore W₁) = PowerSeries.coeff j (rhsCore W₂) := by
  intro j hj
  unfold rhsCore
  have hW2 := coeff_pow_eq_of_le m hW 2
  have h1a : ∀ i ≤ m, PowerSeries.coeff i (dominoCountSeries * W₁) = PowerSeries.coeff i (dominoCountSeries * W₂) :=
    coeff_mul_eq_of_le m (fun _ _ => rfl) hW
  have h1 : ∀ i ≤ m, PowerSeries.coeff i (dominoCountSeries * W₁ * PowerSeries.X) =
      PowerSeries.coeff i (dominoCountSeries * W₂ * PowerSeries.X) :=
    coeff_mul_eq_of_le m h1a (fun _ _ => rfl)
  have hW2X : ∀ i ≤ m, PowerSeries.coeff i (W₁ ^ 2 * PowerSeries.X) = PowerSeries.coeff i (W₂ ^ 2 * PowerSeries.X) :=
    coeff_mul_eq_of_le m hW2 (fun _ _ => rfl)
  have hsub : ∀ i ≤ m, PowerSeries.coeff i (W₁ ^ 2 * PowerSeries.X - (W₁ - 1)) =
      PowerSeries.coeff i (W₂ ^ 2 * PowerSeries.X - (W₂ - 1)) := by
    intro i hi; simp only [map_sub, hW2X i hi, hW i hi]
  have hF := coeff_evalSeries_eq_of_le dominoPoly m hW
  have h2a : ∀ i ≤ m, PowerSeries.coeff i (2 * (W₁ ^ 2 * PowerSeries.X - (W₁ - 1))) =
      PowerSeries.coeff i (2 * (W₂ ^ 2 * PowerSeries.X - (W₂ - 1))) :=
    coeff_mul_eq_of_le m (fun _ _ => rfl) hsub
  have h2 : ∀ i ≤ m, PowerSeries.coeff i (2 * (W₁ ^ 2 * PowerSeries.X - (W₁ - 1)) * evalSeries dominoPoly W₁) =
      PowerSeries.coeff i (2 * (W₂ ^ 2 * PowerSeries.X - (W₂ - 1)) * evalSeries dominoPoly W₂) :=
    coeff_mul_eq_of_le m h2a hF
  simp only [map_add, map_sub, hW2 j hj, h1 j hj, h2 j hj]

noncomputable def VTrunc : ℕ → PowerSeries ℚ
  | 0 => 0
  | n + 1 => PowerSeries.mk fun k =>
      if k ≤ n then PowerSeries.coeff k (VTrunc n)
      else if k = n + 1 then PowerSeries.coeff n (rhsCore (1 + VTrunc n))
      else 0

lemma coeff_VTrunc_mono (n m : ℕ) (hnm : n ≤ m) :
    ∀ k ≤ n, PowerSeries.coeff k (VTrunc m) = PowerSeries.coeff k (VTrunc n) := by
  induction m with
  | zero =>
    intro k hk; have hn : n = 0 := Nat.eq_zero_of_le_zero hnm; subst hn; rfl
  | succ m ih =>
    intro k hk
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · have hnm' : n ≤ m := Nat.le_of_lt_succ hlt
      have hkm : k ≤ m := le_trans hk hnm'
      simp only [VTrunc, PowerSeries.coeff_mk, hkm, ↓reduceIte]
      exact ih hnm' k hk

noncomputable def VSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (VTrunc n)

lemma coeff_VSeries_eq_VTrunc (n : ℕ) :
    ∀ k ≤ n, PowerSeries.coeff k VSeries = PowerSeries.coeff k (VTrunc n) := by
  intro k hk
  simp only [VSeries, PowerSeries.coeff_mk]
  exact (coeff_VTrunc_mono k n hk k (le_refl k)).symm

lemma VSeries_eq : VSeries = PowerSeries.X * rhsCore (1 + VSeries) := by
  ext n
  cases n with
  | zero =>
    simp [VSeries, VTrunc]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [VSeries, PowerSeries.coeff_mk]
    have hnot : ¬ (n + 1 ≤ n) := by omega
    simp only [VTrunc, PowerSeries.coeff_mk, hnot, ↓reduceIte]
    have hW : ∀ j ≤ n, PowerSeries.coeff j (1 + VTrunc n) = PowerSeries.coeff j (1 + VSeries) := by
      intro j hj
      simp only [map_add, coeff_VSeries_eq_VTrunc n j hj]
    exact coeff_rhsCore_eq_of_le n hW n (le_refl n)

noncomputable def polyE (c : PowerSeries ℚ) : PowerSeries ℚ :=
  let z : PowerSeries ℚ := PowerSeries.X
  c ^ 3 * z ^ 4 + 6 * c ^ 2 * z ^ 3 + 2 * c ^ 2 * z ^ 2 + 12 * c * z ^ 2 - 10 * c * z + c + 8 * z - 1

theorem polyE_dominoCountSeries : polyE dominoCountSeries = 0 := by
  let z : PowerSeries ℚ := PowerSeries.X
  let c0 := dominoCountSeries
  let W : PowerSeries ℚ := 1 + VSeries
  let F := evalSeries dominoPoly W
  let G := evalSeries dominoGPoly W
  let Fp := evalSeries (fun k => Polynomial.derivative (dominoPoly k)) W
  let Gp := evalSeries (fun k => Polynomial.derivative (dominoGPoly k)) W
  let A := W ^ 2 * z ^ 2 - W * z + z
  let B := -c0 * W * z ^ 2 - W ^ 2 * z + W - 1
  let C := c0 * W * z - W + 1
  let Aw := 2 * W * z ^ 2 - z
  let Bw := -c0 * z ^ 2 - 2 * W * z + 1
  let Cw := c0 * z - 1
  let Δ := B ^ 2 - 4 * A * C
  let dΔ := 2 * B * Bw - 4 * Aw * C - 4 * A * Cw
  obtain ⟨h1, h2, h3, h4⟩ := domino_series_equations W
  have hquad : A * F ^ 2 + B * F + C = 0 := by
    have hP1 : (1 - z * F) * G - 1 = 0 := sub_eq_zero.mpr h1
    have hP2 : (W - 1) * (F - G) - z * W * (W * F - c0) = 0 := sub_eq_zero.mpr h2
    calc A * F ^ 2 + B * F + C
        = (1 - z * F) * ((W - 1) * (F - G) - z * W * (W * F - c0)) +
          (W - 1) * ((1 - z * F) * G - 1) := by dsimp only [A, B, C]; ring
      _ = 0 := by rw [hP1, hP2]; ring
  have h2AF : 2 * A * F + B = 0 := by
    have hV := VSeries_eq
    have hW1 : W - 1 = VSeries := by dsimp only [W]; ring
    have hcore : VSeries = z * (W ^ 2 + c0 * W * z - 2 * (W ^ 2 * z - (W - 1)) * F) := hV
    calc 2 * A * F + B
        = (W - 1) - z * (W ^ 2 + c0 * W * z - 2 * (W ^ 2 * z - (W - 1)) * F) := by dsimp only [A, B]; ring
      _ = (W - 1) - VSeries := by rw [← hcore]
      _ = VSeries - VSeries := by rw [hW1]
      _ = 0 := sub_self _
  have hderiv : Aw * F ^ 2 + Bw * F + Cw = 0 := by
    have hP1 : (1 - z * F) * G - 1 = 0 := sub_eq_zero.mpr h1
    have hP3 : (1 - z * F) * Gp - z * Fp * G = 0 := sub_eq_zero.mpr h3
    have hP4 : (F - G) + (W - 1) * (Fp - Gp) - z * (2 * W * F - c0 + W ^ 2 * Fp) = 0 := sub_eq_zero.mpr h4
    have hmul : (1 - z * F) * (Aw * F ^ 2 + Bw * F + Cw) = 0 := by
      calc (1 - z * F) * (Aw * F ^ 2 + Bw * F + Cw)
          = (1 - z * F) ^ 2 * ((F - G) + (W - 1) * (Fp - Gp) - z * (2 * W * F - c0 + W ^ 2 * Fp))
            + (1 - z * F) * ((1 - z * F) * G - 1)
            + (W - 1) * (1 - z * F) * ((1 - z * F) * Gp - z * Fp * G)
            + (W - 1) * z * Fp * ((1 - z * F) * G - 1)
            - z * Fp * (A * F ^ 2 + B * F + C)
            - (1 - z * F) * Fp * (2 * A * F + B) := by dsimp only [A, B, C, Aw, Bw, Cw]; ring
        _ = 0 := by rw [hP4, hP1, hP3, hquad, h2AF]; ring
    have h1zF0 : PowerSeries.coeff 0 (1 - z * F) = 1 := by simp [z]
    exact eq_zero_of_mul_eq_zero_at 0 (fun _ hj => by omega) (by rw [h1zF0]; norm_num) hmul
  have hDelta : Δ = 0 := by
    calc Δ = (2 * A * F + B) ^ 2 - 4 * A * (A * F ^ 2 + B * F + C) := by dsimp only [Δ]; ring
      _ = 0 := by rw [h2AF, hquad]; ring
  have hV0 : PowerSeries.coeff 0 VSeries = 0 := by rw [VSeries_eq, ps_coeff_zero_mul, PowerSeries.coeff_zero_X, zero_mul]
  have hW0 : PowerSeries.coeff 0 W = 1 := by dsimp only [W]; rw [map_add, PowerSeries.coeff_zero_one, hV0, add_zero]
  have hc0_0 : PowerSeries.coeff 0 c0 = 1 := coeff_dominoCountSeries_zero
  have hW2_0 : PowerSeries.coeff 0 (W ^ 2) = 1 := by
    rw [sq, ps_coeff_zero_mul, hW0, one_mul]
  have hK0 : PowerSeries.coeff 0 (W ^ 2 * z - (W - 1)) = 0 := by
    rw [map_sub, map_sub, ps_coeff_zero_mul, PowerSeries.coeff_zero_X, mul_zero,
        hW0, PowerSeries.coeff_zero_one, sub_self, sub_self]
  have hV1 : PowerSeries.coeff 1 VSeries = 1 := by
    rw [VSeries_eq, PowerSeries.coeff_succ_X_mul]
    change PowerSeries.coeff 0 (W ^ 2 + c0 * W * z - 2 * (W ^ 2 * z - (W - 1)) * F) = 1
    rw [map_sub, map_add, hW2_0, ps_coeff_zero_mul, PowerSeries.coeff_zero_X, mul_zero, add_zero,
        ps_coeff_zero_mul, ps_coeff_zero_mul, hK0, mul_zero, zero_mul, sub_zero]
  have hW1 : PowerSeries.coeff 1 W = 1 := by
    dsimp only [W]; rw [map_add, PowerSeries.coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0), zero_add, hV1]
  have hW2_1 : PowerSeries.coeff 1 (W ^ 2) = 2 := by
    rw [sq, ps_coeff_one_mul, hW0, hW1]; norm_num
  have hK1 : PowerSeries.coeff 1 (W ^ 2 * z - (W - 1)) = 0 := by
    rw [map_sub, map_sub, show W ^ 2 * z = z * W ^ 2 from mul_comm _ _,
        PowerSeries.coeff_succ_X_mul, hW2_0, hW1, PowerSeries.coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    norm_num
  have hV2 : PowerSeries.coeff 2 VSeries = 3 := by
    rw [VSeries_eq, PowerSeries.coeff_succ_X_mul]
    have h1a : PowerSeries.coeff 1 (c0 * W * z) = 1 := by
      rw [mul_comm (c0 * W) z, PowerSeries.coeff_succ_X_mul, ps_coeff_zero_mul, hc0_0, hW0, mul_one]
    have h2a : PowerSeries.coeff 1 (2 * (W ^ 2 * z - (W - 1)) * F) = 0 := by
      rw [ps_coeff_one_mul]
      have h2C : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
      rw [h2C, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hK0, hK1]; ring
    change PowerSeries.coeff 1 (W ^ 2 + c0 * W * z - 2 * (W ^ 2 * z - (W - 1)) * F) = 3
    rw [map_sub, map_add, hW2_1, h1a, h2a]; norm_num
  have hW2 : PowerSeries.coeff 2 W = 3 := by
    dsimp only [W]; rw [map_add, PowerSeries.coeff_one, ite_eq_right (by decide : (2 : ℕ) ≠ 0), zero_add, hV2]
  have hA_eq : A = z * (W ^ 2 * z - (W - 1)) := by dsimp only [A]; ring
  have hA_zero : ∀ j < 3, PowerSeries.coeff j A = 0 := by
    intro j hj
    rw [hA_eq]
    match j with
    | 0 => rw [ps_coeff_zero_mul, PowerSeries.coeff_zero_X, zero_mul]
    | 1 => rw [PowerSeries.coeff_succ_X_mul]; exact hK0
    | 2 => rw [PowerSeries.coeff_succ_X_mul]; exact hK1
  have hA3 : PowerSeries.coeff 3 A = -1 := by
    rw [hA_eq, PowerSeries.coeff_succ_X_mul, map_sub, map_sub,
        show W ^ 2 * z = z * W ^ 2 from mul_comm _ _, PowerSeries.coeff_succ_X_mul, hW2_1,
        hW2, PowerSeries.coeff_one, ite_eq_right (by decide : (2 : ℕ) ≠ 0)]
    norm_num
  have hdDelta : dΔ = 0 := by
    have hAd : A * dΔ = 0 := by
      calc A * dΔ
          = -4 * A ^ 2 * (Aw * F ^ 2 + Bw * F + Cw)
            + (2 * A * F + B) * (2 * A * Bw + (2 * A * F - B) * Aw)
            + Aw * Δ := by dsimp only [Δ, dΔ]; ring
        _ = 0 := by rw [hderiv, h2AF, hDelta]; ring
    exact eq_zero_of_mul_eq_zero_at 3 hA_zero (by rw [hA3]; norm_num) hAd
  let U : PowerSeries ℚ := -2 - 190 * z ^ 2 - 152 * z ^ 4 - 64 * z ^ 5 + 34 * z + 384 * z ^ 3 - 560 * W * z ^ 4 - 252 * c0 * z ^ 4 - 136 * W ^ 2 * z ^ 4 - 88 * W * z ^ 2 - 46 * c0 ^ 2 * z ^ 6 - 32 * c0 * z ^ 6 - 20 * c0 ^ 2 * z ^ 4 - 20 * c0 ^ 3 * z ^ 6 - 10 * c0 * z ^ 2 - 10 * c0 ^ 4 * z ^ 8 - 4 * c0 ^ 4 * z ^ 9 - 4 * W ^ 2 * z ^ 2 - 2 * c0 ^ 5 * z ^ 10 + 6 * W * z + 16 * c0 ^ 3 * z ^ 8 + 22 * c0 ^ 3 * z ^ 7 + 32 * c0 ^ 2 * z ^ 7 + 32 * W ^ 2 * z ^ 5 + 48 * W ^ 2 * z ^ 3 + 90 * c0 ^ 2 * z ^ 5 + 96 * c0 * z ^ 5 + 96 * W * z ^ 5 + 98 * c0 * z ^ 3 + 392 * W * z ^ 3 - 176 * c0 * W * z ^ 4 - 88 * W * c0 ^ 2 * z ^ 6 - 48 * W * c0 ^ 2 * z ^ 7 - 12 * c0 * W ^ 2 * z ^ 4 - 12 * c0 ^ 2 * W ^ 2 * z ^ 6 - 8 * c0 ^ 2 * W ^ 2 * z ^ 7 - 4 * c0 ^ 3 * W ^ 2 * z ^ 8 + 6 * W * c0 ^ 4 * z ^ 9 + 16 * c0 * W ^ 2 * z ^ 6 + 24 * c0 * W * z ^ 3 + 24 * W * c0 ^ 3 * z ^ 7 + 36 * W * c0 ^ 2 * z ^ 5 + 40 * c0 * W ^ 2 * z ^ 5 + 312 * c0 * W * z ^ 5
  let Vb : PowerSeries ℚ := -1 + W - 95 * z ^ 2 - 80 * z ^ 4 + 17 * z + 192 * z ^ 3 + W ^ 3 * z ^ 2 - c0 ^ 4 * z ^ 8 - 134 * W * z ^ 3 - 127 * W ^ 2 * z ^ 3 - 79 * c0 * z ^ 4 - 32 * W ^ 2 * z ^ 5 - 16 * W * z - 12 * W ^ 3 * z ^ 3 - 8 * c0 * z ^ 5 - 8 * W ^ 3 * z ^ 5 - 6 * c0 ^ 2 * z ^ 4 - 4 * c0 * z ^ 2 - 4 * c0 ^ 3 * z ^ 6 - 2 * z * W ^ 2 + 2 * c0 ^ 3 * z ^ 7 + 4 * W * z ^ 4 + 21 * c0 ^ 2 * z ^ 5 + 24 * c0 ^ 2 * z ^ 6 + 29 * W ^ 2 * z ^ 2 + 32 * W * z ^ 5 + 34 * W ^ 3 * z ^ 4 + 36 * c0 * z ^ 3 + 81 * W * z ^ 2 + 178 * W ^ 2 * z ^ 4 + W * c0 ^ 5 * z ^ 10 + c0 ^ 3 * W ^ 3 * z ^ 8 - 103 * c0 * W ^ 2 * z ^ 5 - 46 * c0 * W * z ^ 3 - 42 * W * c0 ^ 2 * z ^ 5 - 24 * c0 * W * z ^ 5 - 16 * W * c0 ^ 2 * z ^ 7 - 12 * c0 ^ 2 * W ^ 2 * z ^ 5 - 10 * c0 * W ^ 3 * z ^ 5 - 10 * W * c0 ^ 3 * z ^ 7 - 8 * c0 * W ^ 2 * z ^ 3 - 8 * W * c0 ^ 3 * z ^ 8 - 8 * c0 ^ 3 * W ^ 2 * z ^ 7 - 4 * c0 * W ^ 3 * z ^ 6 - 2 * c0 ^ 4 * W ^ 2 * z ^ 9 + 2 * W * c0 ^ 4 * z ^ 9 + 2 * c0 ^ 2 * W ^ 3 * z ^ 7 + 3 * c0 * W ^ 3 * z ^ 4 + 3 * c0 ^ 2 * W ^ 3 * z ^ 6 + 5 * c0 * W * z ^ 2 + 5 * W * c0 ^ 4 * z ^ 8 + 10 * W * c0 ^ 2 * z ^ 4 + 10 * W * c0 ^ 3 * z ^ 6 + 16 * c0 * W * z ^ 6 + 16 * c0 ^ 2 * W ^ 2 * z ^ 7 + 19 * W * c0 ^ 2 * z ^ 6 + 29 * c0 ^ 2 * W ^ 2 * z ^ 6 + 58 * c0 * W ^ 2 * z ^ 4 + 108 * c0 * W * z ^ 4
  let otherFac : PowerSeries ℚ := c0 ^ 2 * z ^ 3 - 4 * c0 * z ^ 2 + c0 * z + 4 * z - 1
  have hBez : (8 * z ^ 4 * otherFac) * polyE c0 = 0 := by
    calc (8 * z ^ 4 * otherFac) * polyE c0
        = U * Δ + Vb * dΔ := by dsimp only [U, Vb, otherFac, polyE, Δ, dΔ, A, B, C, Aw, Bw, Cw]; ring
      _ = 0 := by rw [hDelta, hdDelta]; ring
  have hfac_zero : ∀ j < 4, PowerSeries.coeff j (8 * z ^ 4 * otherFac) = 0 := by
    intro j hj
    have hre : 8 * z ^ 4 * otherFac = z ^ 4 * (8 * otherFac) := by ring
    rw [hre, ps_coeff_mul_range]
    apply Finset.sum_eq_zero; intro i hi
    have hi_lt : i < 4 := by have := Finset.mem_range.mp hi; omega
    have hzi : PowerSeries.coeff i (z ^ 4) = 0 := by
      simp [z, PowerSeries.coeff_X_pow, Nat.ne_of_lt hi_lt]
    rw [hzi, zero_mul]
  have hfac_4 : PowerSeries.coeff 4 (8 * z ^ 4 * otherFac) = -8 := by
    have hre : 8 * z ^ 4 * otherFac = z ^ 4 * (8 * otherFac) := by ring
    rw [hre, ps_coeff_mul_range, Finset.sum_eq_single 4]
    · simp only [Nat.sub_self, z, PowerSeries.coeff_X_pow, ↓reduceIte, one_mul]
      have h8C : (8 : PowerSeries ℚ) = PowerSeries.C 8 := (map_ofNat PowerSeries.C 8).symm
      rw [h8C, PowerSeries.coeff_C_mul]
      have ho0 : PowerSeries.coeff 0 otherFac = -1 := by
        dsimp only [otherFac, z]
        simp only [map_sub, map_add, ps_coeff_zero_mul, PowerSeries.coeff_zero_X,
          PowerSeries.coeff_X_pow, PowerSeries.coeff_zero_one]
        norm_num
      rw [ho0]; norm_num
    · intro i hi hne
      have hi_lt : i < 4 := by have := Finset.mem_range.mp hi; omega
      simp [z, PowerSeries.coeff_X_pow, Nat.ne_of_lt hi_lt]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  exact eq_zero_of_mul_eq_zero_at 4 hfac_zero (by rw [hfac_4]; norm_num) hBez

theorem polyE_two_T3_sub_T4 : polyE (2 * ternarySeries ^ 3 - ternarySeries ^ 4) = 0 := by
  let z : PowerSeries ℚ := PowerSeries.X
  let T := ternarySeries
  have hT : z * T ^ 3 - T + 1 = 0 := by
    have h := ternarySeries_eq
    linear_combination -h
  let QT : PowerSeries ℚ := -1 + T ^ 3 - T - T ^ 2 + 8 * z + z * T ^ 5 - T ^ 7 * z ^ 2 - T ^ 9 * z ^ 3 - 12 * T ^ 5 * z ^ 2 - 12 * T ^ 7 * z ^ 3 - 11 * z * T ^ 3 - 4 * T ^ 4 * z ^ 2 + 6 * T ^ 8 * z ^ 3 + 7 * T ^ 6 * z ^ 2 + 8 * T * z + 8 * z * T ^ 2 + 8 * T ^ 6 * z ^ 3 + 16 * T ^ 3 * z ^ 2
  calc polyE (2 * T ^ 3 - T ^ 4)
      = (z * T ^ 3 - T + 1) * QT := by dsimp only [polyE, QT, z, T]; ring
    _ = 0 := by rw [hT, zero_mul]

theorem polyE_unique {c₁ c₂ : PowerSeries ℚ} (h1 : polyE c₁ = 0) (h2 : polyE c₂ = 0) : c₁ = c₂ := by
  let z : PowerSeries ℚ := PowerSeries.X
  have hre : ∀ c : PowerSeries ℚ, polyE c = 0 →
      c = 1 - 8 * z + z * (10 * c - 12 * c * z - 2 * c ^ 2 * z - 6 * c ^ 2 * z ^ 2 - c ^ 3 * z ^ 3) := by
    intro c hc; unfold polyE at hc; dsimp only [z]; linear_combination hc
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [hre c₁ h1, hre c₂ h2]
    cases n with
    | zero => simp [z]
    | succ m =>
      have hc : ∀ j ≤ m, PowerSeries.coeff j c₁ = PowerSeries.coeff j c₂ :=
        fun j hj => ih j (Nat.lt_succ_of_le hj)
      have hc2 := coeff_pow_eq_of_le m hc 2
      have hc3 := coeff_pow_eq_of_le m hc 3
      have h10 : PowerSeries.coeff m (10 * c₁) = PowerSeries.coeff m (10 * c₂) :=
        coeff_mul_eq_of_le m (fun _ _ => rfl) hc m (le_refl m)
      have h12a : ∀ j ≤ m, PowerSeries.coeff j (12 * c₁) = PowerSeries.coeff j (12 * c₂) :=
        coeff_mul_eq_of_le m (fun _ _ => rfl) hc
      have h12 : PowerSeries.coeff m (12 * c₁ * z) = PowerSeries.coeff m (12 * c₂ * z) :=
        coeff_mul_eq_of_le m h12a (fun _ _ => rfl) m (le_refl m)
      have h2a : ∀ j ≤ m, PowerSeries.coeff j (2 * c₁ ^ 2) = PowerSeries.coeff j (2 * c₂ ^ 2) :=
        coeff_mul_eq_of_le m (fun _ _ => rfl) hc2
      have h2 : PowerSeries.coeff m (2 * c₁ ^ 2 * z) = PowerSeries.coeff m (2 * c₂ ^ 2 * z) :=
        coeff_mul_eq_of_le m h2a (fun _ _ => rfl) m (le_refl m)
      have h6a : ∀ j ≤ m, PowerSeries.coeff j (6 * c₁ ^ 2) = PowerSeries.coeff j (6 * c₂ ^ 2) :=
        coeff_mul_eq_of_le m (fun _ _ => rfl) hc2
      have h6 : PowerSeries.coeff m (6 * c₁ ^ 2 * z ^ 2) = PowerSeries.coeff m (6 * c₂ ^ 2 * z ^ 2) :=
        coeff_mul_eq_of_le m h6a (fun _ _ => rfl) m (le_refl m)
      have h3 : PowerSeries.coeff m (c₁ ^ 3 * z ^ 3) = PowerSeries.coeff m (c₂ ^ 3 * z ^ 3) :=
        coeff_mul_eq_of_le m hc3 (fun _ _ => rfl) m (le_refl m)
      simp only [map_add, map_sub, z, PowerSeries.coeff_succ_X_mul, h10, h12, h2, h6, h3]

theorem card_domino_exact (m : ℕ) :
    Fintype.card (Domino m) =
      2 * (3 * m + 3).factorial / ((m + 2).factorial * (2 * m + 3).factorial) := by
  have hser : dominoCountSeries = 2 * ternarySeries ^ 3 - ternarySeries ^ 4 :=
    polyE_unique polyE_dominoCountSeries polyE_two_T3_sub_T4
  have hcoeff := congrArg (PowerSeries.coeff m) hser
  rw [coeff_two_T3_sub_T4] at hcoeff
  simp only [dominoCountSeries, PowerSeries.coeff_mk, dominoPoly_eval_one] at hcoeff
  exact_mod_cast hcoeff

end Av1324C30aUB
