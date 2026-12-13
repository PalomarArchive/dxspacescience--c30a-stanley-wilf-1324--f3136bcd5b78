module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section


namespace Av1324C30aUB

def walkStep (b : Bool) : ℤ :=
  if b then 1 else -2

def psum {L : ℕ} (f : Fin L → Bool) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, if h : i < L then walkStep (f ⟨i, h⟩) else 0

lemma psum_zero {L : ℕ} (f : Fin L → Bool) : psum f 0 = 0 := by
  simp [psum]

lemma psum_succ {L : ℕ} (f : Fin L → Bool) {k : ℕ} (hk : k < L) :
    psum f (k + 1) = psum f k + walkStep (f ⟨k, hk⟩) := by
  simp [psum, Finset.sum_range_succ, hk]

lemma psum_step_le_one {L : ℕ} (f : Fin L → Bool) {k : ℕ} (hk : k < L) :
    psum f (k + 1) ≤ psum f k + 1 := by
  rw [psum_succ f hk]; unfold walkStep; split_ifs <;> omega

lemma psum_full {L : ℕ} (f : Fin L → Bool) :
    psum f L = ∑ i : Fin L, walkStep (f i) := by
  unfold psum
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < L then walkStep (f ⟨i, h⟩) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

lemma psum_full_of_false_card {r n : ℕ} (f : Fin (3 * n + r) → Bool)
    (hcard : (Finset.univ.filter (fun i => f i = false)).card = n) :
    psum f (3 * n + r) = (r : ℤ) := by
  rw [psum_full]
  set F := Finset.univ.filter (fun i : Fin (3 * n + r) => f i = false)
  set T := Finset.univ.filter (fun i : Fin (3 * n + r) => f i = true)
  have hdisj : Disjoint F T := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [F, T, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; exact Bool.false_ne_true h2
  have hunion : F ∪ T = Finset.univ := by
    ext i; simp only [F, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases f i <;> simp
  have hTcard : T.card = 2 * n + r := by
    have hsum : F.card + T.card = 3 * n + r := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hunion, Finset.sum_union hdisj]
  have hFsum : ∑ i ∈ F, walkStep (f i) = -2 * (n : ℤ) := by
    have : ∑ i ∈ F, walkStep (f i) = ∑ _i ∈ F, (-2 : ℤ) := by
      apply Finset.sum_congr rfl; intro i hi
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [walkStep, hi]
    rw [this, Finset.sum_const, hcard, nsmul_eq_mul]; ring
  have hTsum : ∑ i ∈ T, walkStep (f i) = (2 * n + r : ℤ) := by
    have : ∑ i ∈ T, walkStep (f i) = ∑ _i ∈ T, (1 : ℤ) := by
      apply Finset.sum_congr rfl; intro i hi
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [walkStep, hi]
    rw [this, Finset.sum_const, hTcard, nsmul_eq_mul]; push_cast; ring
  rw [hFsum, hTsum]; ring

lemma discrete_ivt_up1 {g : ℕ → ℤ} (hstep : ∀ k, g (k + 1) ≤ g k + 1)
    {a b : ℕ} (hab : a ≤ b) {y : ℤ} (hlo : g a ≤ y) (hhi : y ≤ g b) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ g k = y := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact ⟨0, le_refl _, le_refl _, le_antisymm hlo hhi⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨b + 1, le_refl _, le_refl _, le_antisymm hlo hhi⟩
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      by_cases hy : y ≤ g b
      · obtain ⟨k, hka, hkb, hgk⟩ := ih hab' hy
        exact ⟨k, hka, Nat.le_succ_of_le hkb, hgk⟩
      · have hgb_lt : g b < y := not_le.mp hy
        have hstep_b := hstep b
        have heq : g (b + 1) = y := by omega
        exact ⟨b + 1, hab, le_refl _, heq⟩

def psump {L : ℕ} (f : Fin L → Bool) (k : ℕ) : ℤ :=
  ((k / L : ℕ) : ℤ) * psum f L + psum f (k % L)

lemma psump_lt {L : ℕ} (f : Fin L → Bool) {k : ℕ} (hk : k < L) :
    psump f k = psum f k := by
  simp [psump, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]

lemma psump_add_L {L : ℕ} (hL : 0 < L) (f : Fin L → Bool) (k : ℕ) :
    psump f (k + L) = psump f k + psum f L := by
  unfold psump
  rw [Nat.add_div_right k hL, Nat.add_mod_right]
  push_cast; ring

lemma psump_add_mul_L {L : ℕ} (hL : 0 < L) (f : Fin L → Bool) (k q : ℕ) :
    psump f (k + q * L) = psump f k + (q : ℤ) * psum f L := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, psump_add_L hL, ih]
    push_cast; ring

lemma psump_succ {L : ℕ} (hL : 0 < L) (f : Fin L → Bool) (k : ℕ) :
    psump f (k + 1) = psump f k + walkStep (f ⟨k % L, Nat.mod_lt k hL⟩) := by
  by_cases hmod : k % L + 1 < L
  · have hdiv : (k + 1) / L = k / L := by
      have := Nat.div_add_mod k L
      have h1 : k + 1 = L * (k / L) + (k % L + 1) := by omega
      rw [h1, Nat.mul_add_div hL, Nat.div_eq_of_lt hmod, add_zero]
    have hrem : (k + 1) % L = k % L + 1 := by
      have := Nat.div_add_mod k L
      have h1 : k + 1 = L * (k / L) + (k % L + 1) := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
    unfold psump
    rw [hdiv, hrem, psum_succ f (Nat.mod_lt k hL)]; ring
  · have hrem_eq : k % L + 1 = L := by have := Nat.mod_lt k hL; omega
    have hdiv : (k + 1) / L = k / L + 1 := by
      have := Nat.div_add_mod k L
      have h1 : k + 1 = L * (k / L + 1) := by rw [Nat.mul_add, mul_one]; omega
      rw [h1, Nat.mul_div_right _ hL]
    have hrem : (k + 1) % L = 0 := by
      have := Nat.div_add_mod k L
      have h1 : k + 1 = L * (k / L + 1) := by rw [Nat.mul_add, mul_one]; omega
      rw [h1, Nat.mul_mod_right]
    unfold psump
    rw [hdiv, hrem, psum_zero, add_zero]
    have hpL : psum f L = psum f (k % L) + walkStep (f ⟨k % L, Nat.mod_lt k hL⟩) := by
      have hps := psum_succ f (Nat.mod_lt k hL)
      exact (congrArg (psum f) hrem_eq.symm).trans hps
    rw [hpL]; push_cast; ring

lemma psump_step_le_one {L : ℕ} (hL : 0 < L) (f : Fin L → Bool) (k : ℕ) :
    psump f (k + 1) ≤ psump f k + 1 := by
  rw [psump_succ hL f k]; unfold walkStep; split_ifs <;> omega

def rotWalk {L : ℕ} (f : Fin L → Bool) (j : Fin L) : Fin L → Bool :=
  fun i => f ⟨(j.val + i.val) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := j.isLt; omega))⟩

lemma psum_rotWalk {L : ℕ} (hL : 0 < L) (f : Fin L → Bool) (j : Fin L) :
    ∀ k ≤ L, psum (rotWalk f j) k = psump f (j.val + k) - psump f j.val := by
  intro k
  induction k with
  | zero => intro _; simp [psum_zero]
  | succ k ih =>
    intro hk
    have hkL : k < L := Nat.lt_of_succ_le hk
    rw [psum_succ (rotWalk f j) hkL, ih hkL.le, Nat.add_succ, psump_succ hL f (j.val + k)]
    unfold rotWalk; ring

lemma rotWalk_false_card {L : ℕ} (f : Fin L → Bool) (j : Fin L) :
    (Finset.univ.filter (fun i => rotWalk f j i = false)).card =
      (Finset.univ.filter (fun i => f i = false)).card := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by have := j.isLt; omega)
  apply Finset.card_bij (fun i _ => ⟨(j.val + i.val) % L, Nat.mod_lt _ hL⟩)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i₁ _ i₂ _ h
    have hval : (j.val + i₁.val) % L = (j.val + i₂.val) % L := congrArg Fin.val h
    have hi1 := i₁.isLt; have hi2 := i₂.isLt; have hj := j.isLt
    apply Fin.ext
    by_cases h1 : j.val + i₁.val < L <;> by_cases h2 : j.val + i₂.val < L
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hmod : (j.val + (b.val + L - j.val) % L) % L = b.val := by
      have hbL := b.isLt; have hjL := j.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : j.val + (b.val + L - j.val) = b.val + L := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hbL]
    refine ⟨⟨(b.val + L - j.val) % L, Nat.mod_lt _ hL⟩, ?_, Fin.ext hmod⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [rotWalk]
    exact (congrArg f (Fin.ext hmod)).trans hb

def AllWalk (r n : ℕ) : Type :=
  { f : Fin (3 * n + r) → Bool // (Finset.univ.filter (fun i => f i = false)).card = n }

instance (r n : ℕ) : Fintype (AllWalk r n) :=
  Subtype.fintype _

lemma card_allWalk (r n : ℕ) : Fintype.card (AllWalk r n) = (3 * n + r).choose n := by
  have h1 : Fintype.card (AllWalk r n) =
      (Finset.powersetCard n (Finset.univ : Finset (Fin (3 * n + r)))).card := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun f _ => Finset.univ.filter (fun i => f.1 i = false))
    · intro f _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.2⟩
    · intro f₁ _ f₂ _ heq
      apply Subtype.ext; funext i
      have hiff : f₁.1 i = false ↔ f₂.1 i = false := by
        have := Finset.ext_iff.mp heq i
        simpa using this
      cases h1 : f₁.1 i <;> cases h2 : f₂.1 i <;> simp_all
    · intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨_, hcard⟩
      refine ⟨⟨fun i => decide (i ∉ S), ?_⟩, Finset.mem_univ _, ?_⟩
      · convert hcard using 2; ext i; simp
      · ext i; simp
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

def isGood {L : ℕ} (f : Fin L → Bool) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ L → 0 < psum f k

instance {L : ℕ} (f : Fin L → Bool) : Decidable (isGood f) :=
  decidable_of_iff (∀ k : Fin L, 0 < psum f (k.val + 1)) (by
    constructor
    · intro h k hk1 hk2
      have h' := h ⟨k - 1, by omega⟩
      rwa [Nat.sub_add_cancel hk1] at h'
    · intro h k
      exact h (k.val + 1) (Nat.succ_pos _) k.isLt)

def GoodWalk (r n : ℕ) : Type :=
  { f : AllWalk r n // isGood f.1 }

instance (r n : ℕ) : Fintype (GoodWalk r n) :=
  Subtype.fintype _

lemma isGood_rotWalk_iff {r n : ℕ} (hr : 0 < r) (f : AllWalk r n) (j : Fin (3 * n + r)) :
    isGood (rotWalk f.1 j) ↔ ∀ k : ℕ, j.val < k → psump f.1 j.val < psump f.1 k := by
  let L := 3 * n + r
  have hL : 0 < L := by omega
  have hpL : psum f.1 L = (r : ℤ) := psum_full_of_false_card f.1 f.2
  constructor
  · intro hg k hjk
    set d := k - j.val
    have hd : 0 < d := by omega
    have hk_eq : k = j.val + d := by omega
    rw [hk_eq]
    by_cases hrem : d % L = 0
    · have hq : 0 < d / L := Nat.pos_of_ne_zero (fun h => by
        have hdm := Nat.div_add_mod d L; rw [h, hrem] at hdm; omega)
      have hd_eq : d = (d / L) * L := by
        have hdm := Nat.div_add_mod d L; rw [Nat.mul_comm] at hdm; omega
      rw [hd_eq, psump_add_mul_L hL, hpL]
      have hqr : (0 : ℤ) < ((d / L : ℕ) : ℤ) * (r : ℤ) :=
        mul_pos (by exact_mod_cast hq) (by exact_mod_cast hr)
      linarith
    · set rem := d % L
      have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem
      have hrem_lt : rem < L := Nat.mod_lt d hL
      have hd_eq : d = rem + (d / L) * L := by
        have hdm := Nat.div_add_mod d L; rw [Nat.mul_comm] at hdm; omega
      rw [hd_eq, ← Nat.add_assoc, psump_add_mul_L hL, hpL]
      have h1 : 0 < psum (rotWalk f.1 j) rem := hg rem hrem_pos hrem_lt.le
      rw [psum_rotWalk hL f.1 j rem hrem_lt.le] at h1
      have hqr : (0 : ℤ) ≤ ((d / L : ℕ) : ℤ) * (r : ℤ) := mul_nonneg (by positivity) (by positivity)
      linarith
  · intro hall k hk1 hk2
    rw [psum_rotWalk hL f.1 j k hk2]
    linarith [hall (j.val + k) (by omega)]

lemma card_good_rotations {r n : ℕ} (hr : 0 < r) (f : AllWalk r n) :
    ((Finset.univ : Finset (Fin (3 * n + r))).filter (fun j => isGood (rotWalk f.1 j))).card = r := by
  let L := 3 * n + r
  have hL : 0 < L := by omega
  have hpL : psum f.1 L = (r : ℤ) := psum_full_of_false_card f.1 f.2
  have hne : (Finset.univ.image (fun i : Fin L => psump f.1 i.val)).Nonempty :=
    ⟨psump f.1 0, Finset.mem_image.mpr ⟨⟨0, hL⟩, Finset.mem_univ _, rfl⟩⟩
  set M : ℤ := (Finset.univ.image (fun i : Fin L => psump f.1 i.val)).min' hne
  have hM_le_fin : ∀ i : Fin L, M ≤ psump f.1 i.val := fun i =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hM_le_all : ∀ k : ℕ, M ≤ psump f.1 k := by
    intro k
    have hk_eq : k = k % L + (k / L) * L := by
      have hdm := Nat.div_add_mod k L; rw [Nat.mul_comm] at hdm; omega
    conv_rhs => rw [hk_eq]
    rw [psump_add_mul_L hL, hpL]
    have h1 := hM_le_fin ⟨k % L, Nat.mod_lt k hL⟩
    have h2 : (0 : ℤ) ≤ ((k / L : ℕ) : ℤ) * (r : ℤ) := mul_nonneg (by positivity) (by positivity)
    linarith
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  have hSm_ne : ∀ m : Fin r, (Finset.univ.filter (fun i : Fin L => psump f.1 i.val = M + (m.val : ℤ))).Nonempty := by
    intro m
    have hhi : M + (m.val : ℤ) ≤ psump f.1 (i₀.val + L) := by
      rw [psump_add_L hL, hi₀, hpL]; omega
    obtain ⟨k, hki0, hk_le, hgk⟩ := discrete_ivt_up1 (psump_step_le_one hL f.1)
      (Nat.le_add_right i₀.val L) (by rw [hi₀]; omega) hhi
    have hk_lt_L : k < L := by
      by_contra hge; push Not at hge
      have hsub : psump f.1 (k - L) + (r : ℤ) = psump f.1 k := by
        have hk' : k - L + L = k := Nat.sub_add_cancel hge
        conv_rhs => rw [← hk']
        rw [psump_add_L hL, hpL]
      have hmin := hM_le_all (k - L)
      have hm := m.isLt
      omega
    exact ⟨⟨k, hk_lt_L⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk⟩⟩
  trans (Finset.univ : Finset (Fin r)).card
  swap
  · exact Fintype.card_fin r
  apply Finset.card_bij (fun j hj =>
    ⟨(psump f.1 j.val - M).toNat, by
      have hg : isGood (rotWalk f.1 j) := (Finset.mem_filter.mp hj).2
      have hall := (isGood_rotWalk_iff hr f j).mp hg
      have hlt := hall (i₀.val + L) (by have := j.isLt; omega)
      rw [psump_add_L hL, hi₀, hpL] at hlt
      have hge := hM_le_fin j
      omega⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ hj₁ j₂ hj₂ heq
    have hg₁ := (isGood_rotWalk_iff hr f j₁).mp (Finset.mem_filter.mp hj₁).2
    have hg₂ := (isGood_rotWalk_iff hr f j₂).mp (Finset.mem_filter.mp hj₂).2
    have hge₁ := hM_le_fin j₁; have hge₂ := hM_le_fin j₂
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hps_eq : psump f.1 j₁.val = psump f.1 j₂.val := by omega
    rcases lt_trichotomy j₁.val j₂.val with h | h | h
    · linarith [hg₁ j₂.val h]
    · exact Fin.ext h
    · linarith [hg₂ j₁.val h]
  · intro m _
    set S := Finset.univ.filter (fun i : Fin L => psump f.1 i.val = M + (m.val : ℤ))
    set jm := S.max' (hSm_ne m)
    have hjm_mem : jm ∈ S := Finset.max'_mem S (hSm_ne m)
    have hjm_eq : psump f.1 jm.val = M + (m.val : ℤ) := (Finset.mem_filter.mp hjm_mem).2
    have hjm_good : isGood (rotWalk f.1 jm) := by
      rw [isGood_rotWalk_iff hr f jm]
      intro k hk
      by_contra hle; push Not at hle
      by_cases hkL : k < L
      · have hhi : M + (m.val : ℤ) ≤ psump f.1 (jm.val + L) := by
          rw [psump_add_L hL, hjm_eq, hpL]; omega
        obtain ⟨t, hkt, ht_le, hgt⟩ := discrete_ivt_up1 (psump_step_le_one hL f.1)
          (by omega : k ≤ jm.val + L) (by omega) hhi
        by_cases htL : t < L
        · have ht_mem : (⟨t, htL⟩ : Fin L) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          have ht_le_jm : (⟨t, htL⟩ : Fin L) ≤ jm := Finset.le_max' S _ ht_mem
          have : t ≤ jm.val := ht_le_jm
          omega
        · push Not at htL
          have hsub : psump f.1 (t - L) + (r : ℤ) = psump f.1 t := by
            have ht' : t - L + L = t := Nat.sub_add_cancel htL
            conv_rhs => rw [← ht']
            rw [psump_add_L hL, hpL]
          have hmin := hM_le_all (t - L)
          have hm := m.isLt
          omega
      · push Not at hkL
        have hsub : psump f.1 (k - L) + (r : ℤ) = psump f.1 k := by
          have hk' : k - L + L = k := Nat.sub_add_cancel hkL
          conv_rhs => rw [← hk']
          rw [psump_add_L hL, hpL]
        have hmin := hM_le_all (k - L)
        have hm := m.isLt
        omega
    refine ⟨jm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm_good⟩, ?_⟩
    apply Fin.ext; dsimp only; omega

theorem raney_card_mul {r n : ℕ} (hr : 0 < r) :
    (3 * n + r) * Fintype.card (GoodWalk r n) = r * (3 * n + r).choose n := by
  let L := 3 * n + r
  have hL : 0 < L := by omega
  let P : Finset (AllWalk r n × Fin L) := Finset.univ.filter (fun p => isGood (rotWalk p.1.1 p.2))
  have h1 : P.card = r * Fintype.card (AllWalk r n) := by
    have hfib : P.card = ∑ f : AllWalk r n,
        ((Finset.univ : Finset (Fin L)).filter (fun j => isGood (rotWalk f.1 j))).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.ext_iff.mp h).2)
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨_, hj⟩
        exact ⟨(x.1, x.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
    rw [hfib]
    have hcongr : ∀ f : AllWalk r n,
        ((Finset.univ : Finset (Fin L)).filter (fun j => isGood (rotWalk f.1 j))).card = r :=
      fun f => card_good_rotations hr f
    simp [hcongr, mul_comm]
  have h2 : P.card = L * Fintype.card (GoodWalk r n) := by
    rw [show L * Fintype.card (GoodWalk r n) = (Finset.univ : Finset (Fin L × GoodWalk r n)).card by simp]
    apply Finset.card_bij (fun p hp =>
      (p.2, ⟨⟨rotWalk p.1.1 p.2, rotWalk_false_card p.1.1 p.2 ▸ p.1.2⟩,
             (Finset.mem_filter.mp hp).2⟩))
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ heq
      have hj : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hrot : rotWalk p₁.1.1 p₁.2 = rotWalk p₂.1.1 p₂.2 :=
        congrArg (fun x : Fin L × GoodWalk r n => x.2.1.1) heq
      rw [hj] at hrot
      apply Prod.ext
      · apply Subtype.ext; funext b
        have hbL := b.isLt; have hjL := p₂.2.isLt
        let i : Fin L := ⟨(b.val + L - p₂.2.val) % L, Nat.mod_lt _ hL⟩
        have hi := congrFun hrot i
        have hmod : (p₂.2.val + i.val) % L = b.val := by
          dsimp only [i]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : p₂.2.val + (b.val + L - p₂.2.val) = b.val + L := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hbL]
        simp only [rotWalk] at hi
        convert hi using 2 <;> exact Fin.ext hmod.symm
      · exact hj
    · intro q _
      rcases q with ⟨j, g⟩
      let jInv : Fin L := ⟨(L - j.val) % L, Nat.mod_lt _ hL⟩
      let f0 : AllWalk r n := ⟨rotWalk g.1.1 jInv, rotWalk_false_card g.1.1 jInv ▸ g.1.2⟩
      have hback : rotWalk f0.1 j = g.1.1 := by
        funext i
        simp only [f0, rotWalk, jInv]
        have hiL := i.isLt; have hjL := j.isLt
        have hmod : ((L - j.val) % L + (j.val + i.val) % L) % L = i.val := by
          rw [← Nat.add_mod]
          have hsum : L - j.val + (j.val + i.val) = i.val + L := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
        exact congrArg g.1.1 (Fin.ext hmod)
      refine ⟨(f0, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hback.symm ▸ g.2⟩, ?_⟩
      apply Prod.ext
      · rfl
      · apply Subtype.ext; apply Subtype.ext; exact hback
  rw [← h2, h1, card_allWalk]

theorem card_goodWalk_add (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Fintype.card (GoodWalk (a + b) n) =
      ∑ i ∈ Finset.range (n + 1), Fintype.card (GoodWalk a i) * Fintype.card (GoodWalk b (n - i)) := by
  let L := 3 * n + (a + b)
  have hlast_ne : ∀ g : GoodWalk (a + b) n,
      ((Finset.range (L + 1)).filter (fun t => psum g.1.1 t = (a : ℤ))).Nonempty := by
    intro g
    have hpL : psum g.1.1 L = ((a + b : ℕ) : ℤ) := psum_full_of_false_card g.1.1 g.1.2
    have hstep : ∀ k, psum g.1.1 (k + 1) ≤ psum g.1.1 k + 1 := by
      intro k
      by_cases hk : k < L
      · exact psum_step_le_one g.1.1 hk
      · simp [psum, Finset.sum_range_succ, hk, L]
    obtain ⟨t, _, htL, hgt⟩ := discrete_ivt_up1 hstep (Nat.zero_le L) (y := (a : ℤ))
      (by rw [psum_zero]; omega) (by rw [hpL]; omega)
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le htL), hgt⟩⟩
  have hlen_of_psum : ∀ (g : Fin L → Bool) {t : ℕ} (ht : t ≤ L) (c : ℕ),
      (Finset.univ.filter (fun x : Fin t => g ⟨x.val, lt_of_lt_of_le x.isLt ht⟩ = false)).card = c →
      psum g t = (a : ℤ) → t = 3 * c + a := by
    intro g t ht c hc hpt
    let g1 : Fin t → Bool := fun x => g ⟨x.val, lt_of_lt_of_le x.isLt ht⟩
    have hp1 : psum g1 t = psum g t := by
      unfold psum; apply Finset.sum_congr rfl; intro k hk
      have hkt : k < t := Finset.mem_range.mp hk
      have hkL : k < L := lt_of_lt_of_le hkt ht
      simp [g1, hkt, hkL]
    have hsum1 : psum g1 t = (t : ℤ) - 3 * (c : ℤ) := by
      rw [psum_full]
      set F := Finset.univ.filter (fun x : Fin t => g1 x = false)
      set T := Finset.univ.filter (fun x : Fin t => g1 x = true)
      have hdisj : Disjoint F T := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [F, T, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2; exact Bool.false_ne_true h2
      have hunion : F ∪ T = Finset.univ := by
        ext x; simp only [F, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases g1 x <;> simp
      have hTcard : T.card + c = t := by
        rw [← hc, add_comm, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      rw [← hunion, Finset.sum_union hdisj]
      have hFs : ∑ x ∈ F, walkStep (g1 x) = -2 * (c : ℤ) := by
        have : ∑ x ∈ F, walkStep (g1 x) = ∑ _x ∈ F, (-2 : ℤ) := by
          apply Finset.sum_congr rfl; intro x hx
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx; simp [walkStep, hx]
        rw [this, Finset.sum_const, hc, nsmul_eq_mul]; ring
      have hTs : ∑ x ∈ T, walkStep (g1 x) = (T.card : ℤ) := by
        have : ∑ x ∈ T, walkStep (g1 x) = ∑ _x ∈ T, (1 : ℤ) := by
          apply Finset.sum_congr rfl; intro x hx
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx; simp [walkStep, hx]
        rw [this, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hFs, hTs]; omega
    omega
  have hrhs : ∑ i ∈ Finset.range (n + 1), Fintype.card (GoodWalk a i) * Fintype.card (GoodWalk b (n - i)) =
      ((Finset.range (n + 1)).sigma (fun i =>
        (Finset.univ : Finset (GoodWalk a i)) ×ˢ (Finset.univ : Finset (GoodWalk b (n - i))))).card := by
    rw [Finset.card_sigma]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ]
  rw [hrhs, ← Finset.card_univ]
  let tOf (g : GoodWalk (a + b) n) : ℕ :=
    ((Finset.range (L + 1)).filter (fun t => psum g.1.1 t = (a : ℤ))).max' (hlast_ne g)
  have htOf_spec : ∀ g : GoodWalk (a + b) n,
      tOf g ≤ L ∧ psum g.1.1 (tOf g) = (a : ℤ) ∧
      ∀ s, tOf g < s → s ≤ L → (a : ℤ) < psum g.1.1 s := by
    intro g
    have hmem := Finset.max'_mem _ (hlast_ne g)
    rcases Finset.mem_filter.mp hmem with ⟨hrm, hpa⟩
    have htL : tOf g ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hrm)
    refine ⟨htL, hpa, fun s hts hsL => ?_⟩
    by_contra hle; push Not at hle
    have hpL : psum g.1.1 L = ((a + b : ℕ) : ℤ) := psum_full_of_false_card g.1.1 g.1.2
    have hstep : ∀ k, psum g.1.1 (k + 1) ≤ psum g.1.1 k + 1 := by
      intro k
      by_cases hk : k < L
      · exact psum_step_le_one g.1.1 hk
      · simp [psum, Finset.sum_range_succ, hk, L]
    obtain ⟨u, hsu, huL, hpu⟩ := discrete_ivt_up1 hstep hsL (y := (a : ℤ)) hle (by rw [hpL]; omega)
    have humem : u ∈ (Finset.range (L + 1)).filter (fun t => psum g.1.1 t = (a : ℤ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le huL), hpu⟩
    have hule : u ≤ tOf g := Finset.le_max' _ _ humem
    omega
  have hpsum_shift : ∀ (f : Fin L → Bool) {t : ℕ} (ht : t ≤ L) (k : ℕ) (hk : t + k ≤ L),
      psum (fun x : Fin (L - t) => f ⟨t + x.val, by omega⟩) k = psum f (t + k) - psum f t := by
    intro f t ht k
    induction k with
    | zero => intro _; simp [psum_zero]
    | succ k ih =>
      intro hk
      have h1 : t + (k + 1) = (t + k) + 1 := by omega
      rw [psum_succ _ (by omega : k < L - t), ih (by omega), h1, psum_succ f (by omega)]
      ring
  let concat (i : ℕ) (hi : i ≤ n) (g1 : GoodWalk a i) (g2 : GoodWalk b (n - i)) : GoodWalk (a + b) n := by
    let f : Fin L → Bool := fun x =>
      if h : x.val < 3 * i + a then g1.1.1 ⟨x.val, h⟩
      else g2.1.1 ⟨x.val - (3 * i + a), by omega⟩
    have hf_card : (Finset.univ.filter (fun x : Fin L => f x = false)).card = n := by
      let S1 := (Finset.univ : Finset (Fin L)).filter (fun x => f x = false ∧ x.val < 3 * i + a)
      let S2 := (Finset.univ : Finset (Fin L)).filter (fun x => f x = false ∧ ¬ x.val < 3 * i + a)
      have hsp : Finset.univ.filter (fun x : Fin L => f x = false) = S1 ∪ S2 := by
        ext x; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have hS1 : S1.card = i := by
        rw [← g1.1.2]
        apply Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2.2⟩)
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, hfx, hlt⟩
          simp only [f, hlt, ↓reduceDIte] at hfx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
        · intro x₁ _ x₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro y hy
          have hylt : y.val < L := by have := y.isLt; omega
          refine ⟨⟨y.val, hylt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, y.isLt⟩, rfl⟩
          simp only [f, y.isLt, ↓reduceDIte]; exact (Finset.mem_filter.mp hy).2
      have hS2 : S2.card = n - i := by
        rw [← g2.1.2]
        apply Finset.card_bij (fun x hx => ⟨x.val - (3 * i + a), by have := x.isLt; omega⟩)
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, hfx, hge⟩
          simp only [f, hge, ↓reduceDIte] at hfx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
        · intro x₁ hx₁ x₂ hx₂ h
          have h1 := (Finset.mem_filter.mp hx₁).2.2; have h2 := (Finset.mem_filter.mp hx₂).2.2
          have hv := Fin.mk.inj h; exact Fin.ext (by omega)
        · intro y hy
          have hylt : 3 * i + a + y.val < L := by have := y.isLt; omega
          have hnot : ¬ 3 * i + a + y.val < 3 * i + a := by omega
          refine ⟨⟨3 * i + a + y.val, hylt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hnot⟩, ?_⟩
          · simp only [f, hnot, ↓reduceDIte]
            convert (Finset.mem_filter.mp hy).2 using 2; apply Fin.ext; dsimp only; omega
          · apply Fin.ext; dsimp only; omega
      rw [hsp, Finset.card_union_of_disjoint hdisj, hS1, hS2]; omega
    have hpre1 : ∀ k ≤ 3 * i + a, psum f k = psum g1.1.1 k := by
      intro k hk; unfold psum; apply Finset.sum_congr rfl; intro j hj
      have hj1 : j < 3 * i + a := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      have hjL : j < L := by omega
      simp [f, hj1, hjL]
    have hpre2 : ∀ k ≤ 3 * (n - i) + b, psum f (3 * i + a + k) = (a : ℤ) + psum g2.1.1 k := by
      intro k hk
      have hsub := hpsum_shift f (by omega : 3 * i + a ≤ L) k (by omega)
      have hpa : psum f (3 * i + a) = (a : ℤ) := by
        rw [hpre1 _ (le_refl _)]; exact psum_full_of_false_card g1.1.1 g1.1.2
      have heq : psum (fun x : Fin (L - (3 * i + a)) => f ⟨3 * i + a + x.val, by omega⟩) k = psum g2.1.1 k := by
        unfold psum; apply Finset.sum_congr rfl; intro j hj
        have hjk : j < 3 * (n - i) + b := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
        have hj' : j < L - (3 * i + a) := by omega
        have hnot : ¬ 3 * i + a + j < 3 * i + a := by omega
        simp only [hj', hjk, ↓reduceDIte, f, hnot]
        exact congrArg walkStep (congrArg g2.1.1 (Fin.ext (by dsimp only; omega)))
      linarith
    have hfg : isGood f := by
      intro k hk1 hk2
      by_cases hle : k ≤ 3 * i + a
      · rw [hpre1 k hle]; exact g1.2 k hk1 hle
      · have hk_eq : k = 3 * i + a + (k - (3 * i + a)) := by omega
        rw [hk_eq, hpre2 _ (by omega)]
        have hg2 := g2.2 (k - (3 * i + a)) (by omega) (by omega)
        omega
    exact ⟨⟨f, hf_card⟩, hfg⟩
  symm
  apply Finset.card_bij (fun x hx =>
    concat x.1 (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1)) x.2.1 x.2.2)
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ heq
    have hi1 : x₁.1 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sigma.mp hx₁).1)
    have hi2 : x₂.1 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sigma.mp hx₂).1)
    have ht_concat : ∀ (i : ℕ) (hi : i ≤ n) (g1 : GoodWalk a i) (g2 : GoodWalk b (n - i)),
        tOf (concat i hi g1 g2) = 3 * i + a := by
      intro i hi g1 g2
      set g := concat i hi g1 g2
      have hsp := htOf_spec g
      have hp_t : psum g.1.1 (3 * i + a) = (a : ℤ) := by
        have hpre : psum g.1.1 (3 * i + a) = psum g1.1.1 (3 * i + a) := by
          unfold psum; apply Finset.sum_congr rfl; intro j hj
          have hj1 : j < 3 * i + a := Finset.mem_range.mp hj
          have hjL : j < 3 * n + (a + b) := by omega
          simp [g, concat, hj1, hjL]
        rw [hpre]; exact psum_full_of_false_card g1.1.1 g1.1.2
      have hge : 3 * i + a ≤ tOf g :=
        Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_t⟩)
      by_contra hne
      have hgt : 3 * i + a < tOf g := lt_of_le_of_ne hge (Ne.symm hne)
      have hsh := hpsum_shift g.1.1 (by omega : 3 * i + a ≤ L) (tOf g - (3 * i + a)) (by omega)
      have hsum_eq : 3 * i + a + (tOf g - (3 * i + a)) = tOf g := by omega
      rw [hsum_eq, hp_t, hsp.2.1, sub_self] at hsh
      have heq2 : psum (fun x : Fin (L - (3 * i + a)) => g.1.1 ⟨3 * i + a + x.val, by omega⟩)
          (tOf g - (3 * i + a)) = psum g2.1.1 (tOf g - (3 * i + a)) := by
        unfold psum; apply Finset.sum_congr rfl; intro j hj
        have hjk : j < 3 * (n - i) + b := by have := Finset.mem_range.mp hj; omega
        have hj' : j < L - (3 * i + a) := by omega
        have hnot : ¬ 3 * i + a + j < 3 * i + a := by omega
        simp only [hj', hjk, ↓reduceDIte, g, concat, hnot]
        exact congrArg walkStep (congrArg g2.1.1 (Fin.ext (by dsimp only; omega)))
      have hpos := g2.2 (tOf g - (3 * i + a)) (by omega) (by omega)
      omega
    have ht1 := ht_concat x₁.1 hi1 x₁.2.1 x₁.2.2
    have ht2 := ht_concat x₂.1 hi2 x₂.2.1 x₂.2.2
    rw [heq] at ht1
    have hi_eq : x₁.1 = x₂.1 := by omega
    rcases x₁ with ⟨i₁, g1a, g2a⟩
    rcases x₂ with ⟨i₂, g1b, g2b⟩
    dsimp only at hi_eq heq hi1 hi2
    subst hi_eq
    have hf_eq : (concat i₁ hi1 g1a g2a).1.1 = (concat i₁ hi2 g1b g2b).1.1 :=
      congrArg (fun g => g.1.1) heq
    have hg1 : g1a = g1b := by
      apply Subtype.ext; apply Subtype.ext; funext y
      have h := congrFun hf_eq ⟨y.val, by have := y.isLt; omega⟩
      simp only [concat, y.isLt, ↓reduceDIte] at h
      exact h
    have hg2 : g2a = g2b := by
      apply Subtype.ext; apply Subtype.ext; funext y
      have h := congrFun hf_eq ⟨3 * i₁ + a + y.val, by have := y.isLt; omega⟩
      have hnot : ¬ 3 * i₁ + a + y.val < 3 * i₁ + a := by omega
      simp only [concat, hnot, ↓reduceDIte] at h
      convert h using 2 <;> (apply Fin.ext; dsimp only; omega)
    subst hg1; subst hg2; rfl
  · intro g _
    have hsp := htOf_spec g
    set t := tOf g
    set c := (Finset.univ.filter (fun x : Fin t => g.1.1 ⟨x.val, lt_of_lt_of_le x.isLt hsp.1⟩ = false)).card
    have ht_eq : t = 3 * c + a := hlen_of_psum g.1.1 hsp.1 c rfl hsp.2.1
    let S1 := (Finset.univ : Finset (Fin L)).filter (fun x => g.1.1 x = false ∧ x.val < 3 * c + a)
    let S2 := (Finset.univ : Finset (Fin L)).filter (fun x => g.1.1 x = false ∧ ¬ x.val < 3 * c + a)
    have hS1_eq_c : S1.card = c := by
      change S1.card = (Finset.univ.filter (fun x : Fin t => g.1.1 ⟨x.val, lt_of_lt_of_le x.isLt hsp.1⟩ = false)).card
      apply Finset.card_bij (fun x hx => ⟨x.val, by have := (Finset.mem_filter.mp hx).2.2; omega⟩)
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
      · intro x₁ _ x₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro y hy
        have hylt : y.val < 3 * c + a := by have := y.isLt; omega
        exact ⟨⟨y.val, lt_of_lt_of_le y.isLt hsp.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2, hylt⟩, rfl⟩
    have hc_le : c ≤ n := by
      calc c = S1.card := hS1_eq_c.symm
        _ ≤ (Finset.univ.filter (fun x : Fin L => g.1.1 x = false)).card :=
            Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
        _ = n := g.1.2
    let g1f : Fin (3 * c + a) → Bool := fun x => g.1.1 ⟨x.val, by have := x.isLt; omega⟩
    let g2f : Fin (3 * (n - c) + b) → Bool := fun x => g.1.1 ⟨3 * c + a + x.val, by have := x.isLt; omega⟩
    have hg1_card : (Finset.univ.filter (fun x : Fin (3 * c + a) => g1f x = false)).card = c := by
      trans S1.card
      swap
      · exact hS1_eq_c
      symm
      apply Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2.2⟩)
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
      · intro x₁ _ x₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro y hy
        exact ⟨⟨y.val, by have := y.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2, y.isLt⟩, rfl⟩
    have hg2_card : (Finset.univ.filter (fun x : Fin (3 * (n - c) + b) => g2f x = false)).card = n - c := by
      have hspU : Finset.univ.filter (fun x : Fin L => g.1.1 x = false) = S1 ∪ S2 := by
        ext x; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have hS2 : S2.card = (Finset.univ.filter (fun x : Fin (3 * (n - c) + b) => g2f x = false)).card := by
        apply Finset.card_bij (fun x hx => ⟨x.val - (3 * c + a), by have := x.isLt; omega⟩)
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, hfx, hge⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [g2f]; convert hfx using 2; apply Fin.ext; dsimp only; omega
        · intro x₁ hx₁ x₂ hx₂ h
          have h1 := (Finset.mem_filter.mp hx₁).2.2; have h2 := (Finset.mem_filter.mp hx₂).2.2
          have hv := Fin.mk.inj h; exact Fin.ext (by omega)
        · intro y hy
          have hnot : ¬ 3 * c + a + y.val < 3 * c + a := by omega
          refine ⟨⟨3 * c + a + y.val, by have := y.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2, hnot⟩, ?_⟩
          apply Fin.ext; dsimp only; omega
      have htot := g.1.2
      rw [hspU, Finset.card_union_of_disjoint hdisj, hS1_eq_c, hS2] at htot
      omega
    have hg1_good : isGood g1f := by
      intro k hk1 hk2
      have hpeq : psum g1f k = psum g.1.1 k := by
        unfold psum; apply Finset.sum_congr rfl; intro j hj
        have hj1 : j < 3 * c + a := lt_of_lt_of_le (Finset.mem_range.mp hj) hk2
        have hjL : j < 3 * n + (a + b) := by omega
        simp [g1f, hj1, hjL]
      rw [hpeq]; exact g.2 k hk1 (by omega)
    have hg2_good : isGood g2f := by
      intro k hk1 hk2
      have hsh := hpsum_shift g.1.1 (by omega : 3 * c + a ≤ L) k (by omega)
      have heq2 : psum (fun x : Fin (L - (3 * c + a)) => g.1.1 ⟨3 * c + a + x.val, by omega⟩) k = psum g2f k := by
        unfold psum; apply Finset.sum_congr rfl; intro j hj
        have hjk : j < 3 * (n - c) + b := lt_of_lt_of_le (Finset.mem_range.mp hj) hk2
        have hj' : j < L - (3 * c + a) := by omega
        simp [g2f, hjk, hj']
      have hgt := hsp.2.2 (3 * c + a + k) (by omega) (by omega)
      rw [heq2] at hsh
      rw [← ht_eq, hsp.2.1] at hsh
      rw [← ht_eq] at hgt
      omega
    let g1 : GoodWalk a c := ⟨⟨g1f, hg1_card⟩, hg1_good⟩
    let g2 : GoodWalk b (n - c) := ⟨⟨g2f, hg2_card⟩, hg2_good⟩
    refine ⟨⟨c, (g1, g2)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc_le),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext; funext x
    dsimp only [concat]
    by_cases hlt : x.val < 3 * c + a
    · simp only [hlt, ↓reduceDIte, g1, g1f]
    · simp only [hlt, ↓reduceDIte, g2, g2f]
      exact congrArg g.1.1 (Fin.ext (by dsimp only; omega))

theorem card_goodWalk_one_succ (n : ℕ) :
    Fintype.card (GoodWalk 1 (n + 1)) = Fintype.card (GoodWalk 3 n) := by
  have hlen : 3 * (n + 1) + 1 = (3 * n + 3) + 1 := by omega
  rw [← Finset.card_univ, ← Finset.card_univ]
  apply Finset.card_bij (fun g _ =>
    ⟨⟨fun i : Fin (3 * n + 3) => g.1.1 ⟨i.val, by have := i.isLt; omega⟩, by
      have hlast : g.1.1 ⟨3 * n + 3, by omega⟩ = false := by
        by_contra hne
        have htrue : g.1.1 ⟨3 * n + 3, by omega⟩ = true := by
          cases h : g.1.1 ⟨3 * n + 3, by omega⟩ <;> simp_all
        have hfull : psum g.1.1 (3 * (n + 1) + 1) = 1 := psum_full_of_false_card g.1.1 g.1.2
        have hfull' : psum g.1.1 (3 * n + 4) = 1 := (congrArg (psum g.1.1) (by omega)).trans hfull
        have hsucc : psum g.1.1 (3 * n + 4) = psum g.1.1 (3 * n + 3) + 1 := by
          rw [psum_succ g.1.1 (by omega), htrue]; rfl
        have hpos := g.2 (3 * n + 3) (by omega) (by omega)
        omega
      let S := Finset.univ.filter (fun i : Fin (3 * (n + 1) + 1) => g.1.1 i = false)
      let T := Finset.univ.filter (fun i : Fin (3 * n + 3) => g.1.1 ⟨i.val, by have := i.isLt; omega⟩ = false)
      have hlast_mem : (⟨3 * n + 3, by omega⟩ : Fin (3 * (n + 1) + 1)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
      have hS_er : (S.erase ⟨3 * n + 3, by omega⟩).card = T.card := by
        apply Finset.card_bij (fun i hi => ⟨i.val, by
          have h1 := (Finset.mem_erase.mp hi).1
          have h2 := i.isLt
          have hne : i.val ≠ 3 * n + 3 := fun h => h1 (Fin.ext h)
          omega⟩)
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro y hy
          refine ⟨⟨y.val, by have := y.isLt; omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := Fin.mk.inj h; omega,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩, rfl⟩
      have hc := Finset.card_erase_of_mem hlast_mem
      have hSc : S.card = n + 1 := g.1.2
      change T.card = n
      omega⟩, by
      intro k hk1 hk2
      have hpeq : psum (fun i : Fin (3 * n + 3) => g.1.1 ⟨i.val, by have := i.isLt; omega⟩) k = psum g.1.1 k := by
        unfold psum; apply Finset.sum_congr rfl; intro j hj
        have hj1 : j < 3 * n + 3 := lt_of_lt_of_le (Finset.mem_range.mp hj) hk2
        have hj2 : j < 3 * (n + 1) + 1 := by omega
        simp [hj1, hj2]
      rw [hpeq]; exact g.2 k hk1 (by omega)⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro g₁ _ g₂ _ heq
    have hpre : ∀ i : Fin (3 * n + 3),
        g₁.1.1 ⟨i.val, by have := i.isLt; omega⟩ = g₂.1.1 ⟨i.val, by have := i.isLt; omega⟩ :=
      fun i => congrFun (congrArg (fun g : GoodWalk 3 n => g.1.1) heq) i
    have hlast : ∀ g : GoodWalk 1 (n + 1), g.1.1 ⟨3 * n + 3, by omega⟩ = false := by
      intro g; by_contra hne
      have htrue : g.1.1 ⟨3 * n + 3, by omega⟩ = true := by
        cases h : g.1.1 ⟨3 * n + 3, by omega⟩ <;> simp_all
      have hfull : psum g.1.1 (3 * (n + 1) + 1) = 1 := psum_full_of_false_card g.1.1 g.1.2
      have hfull' : psum g.1.1 (3 * n + 4) = 1 := (congrArg (psum g.1.1) (by omega)).trans hfull
      have hsucc : psum g.1.1 (3 * n + 4) = psum g.1.1 (3 * n + 3) + 1 := by
        rw [psum_succ g.1.1 (by omega), htrue]; rfl
      have hpos := g.2 (3 * n + 3) (by omega) (by omega)
      omega
    apply Subtype.ext; apply Subtype.ext; funext x
    by_cases hx : x.val < 3 * n + 3
    · exact hpre ⟨x.val, hx⟩
    · have hxeq : x = ⟨3 * n + 3, by omega⟩ := Fin.ext (by have := x.isLt; dsimp only; omega)
      rw [hxeq, hlast g₁, hlast g₂]
  · intro g _
    let f : Fin (3 * (n + 1) + 1) → Bool := fun x =>
      if h : x.val < 3 * n + 3 then g.1.1 ⟨x.val, h⟩ else false
    have hf_card : (Finset.univ.filter (fun x : Fin (3 * (n + 1) + 1) => f x = false)).card = n + 1 := by
      let S := Finset.univ.filter (fun x : Fin (3 * (n + 1) + 1) => f x = false)
      have hlast_mem : (⟨3 * n + 3, by omega⟩ : Fin (3 * (n + 1) + 1)) ∈ S := by
        simp [S, f]
      have hS_er : (S.erase ⟨3 * n + 3, by omega⟩).card = n := by
        trans (Finset.univ.filter (fun x : Fin (3 * n + 3) => g.1.1 x = false)).card
        · apply Finset.card_bij (fun x hx => ⟨x.val, by
            have h1 := (Finset.mem_erase.mp hx).1
            have h2 := x.isLt
            have hne : x.val ≠ 3 * n + 3 := fun h => h1 (Fin.ext h)
            omega⟩)
          · intro x hx
            have hfx := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
            have hlt : x.val < 3 * n + 3 := by
              have h1 := (Finset.mem_erase.mp hx).1
              have h2 := x.isLt
              have hne : x.val ≠ 3 * n + 3 := fun h => h1 (Fin.ext h)
              omega
            simp only [f, hlt, ↓reduceDIte] at hfx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
          · intro x₁ _ x₂ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro y hy
            refine ⟨⟨y.val, by have := y.isLt; omega⟩,
              Finset.mem_erase.mpr ⟨fun h => by have := Fin.mk.inj h; omega,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, y.isLt, (Finset.mem_filter.mp hy).2]⟩⟩, rfl⟩
        · exact g.1.2
      have hc := Finset.card_erase_of_mem hlast_mem
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨_, hlast_mem⟩
      change S.card = n + 1
      omega
    have hfg : isGood f := by
      intro k hk1 hk2
      by_cases hk3 : k ≤ 3 * n + 3
      · have hpeq : psum f k = psum g.1.1 k := by
          unfold psum; apply Finset.sum_congr rfl; intro j hj
          have hj1 : j < 3 * n + 3 := lt_of_lt_of_le (Finset.mem_range.mp hj) hk3
          have hj2 : j < 3 * (n + 1) + 1 := by omega
          simp [f, hj1, hj2]
        rw [hpeq]; exact g.2 k hk1 hk3
      · have hkeq : k = 3 * (n + 1) + 1 := by omega
        rw [hkeq, psum_full_of_false_card f hf_card]; norm_num
    refine ⟨⟨⟨f, hf_card⟩, hfg⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext; apply Subtype.ext; funext i
    simp [f, i.isLt]

lemma card_goodWalk_one_zero : Fintype.card (GoodWalk 1 0) = 1 := by
  have h := raney_card_mul (r := 1) (n := 0) (by decide)
  norm_num at h; exact h

noncomputable def ternarySeries : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (Fintype.card (GoodWalk 1 n) : ℚ))

lemma coeff_ternarySeries_pow {r : ℕ} (hr : 0 < r) (n : ℕ) :
    PowerSeries.coeff n (ternarySeries ^ r) = (Fintype.card (GoodWalk r n) : ℚ) := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr'
    · simp [ternarySeries]
    · rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (ternarySeries ^ r) * PowerSeries.coeff j ternarySeries)]
      simp_rw [ih hr', ternarySeries, PowerSeries.coeff_mk]
      have hconv := card_goodWalk_add r 1 n hr' (by decide)
      exact_mod_cast hconv.symm

theorem ternarySeries_eq :
    ternarySeries = 1 + PowerSeries.X * ternarySeries ^ 3 := by
  ext n
  cases n with
  | zero =>
    simp [ternarySeries, card_goodWalk_one_zero]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
        PowerSeries.coeff_succ_X_mul, coeff_ternarySeries_pow (by decide : 0 < 3)]
    simp [ternarySeries, card_goodWalk_one_succ]

theorem coeff_two_T3_sub_T4 (n : ℕ) :
    PowerSeries.coeff n (2 * ternarySeries ^ 3 - ternarySeries ^ 4) =
      ((2 * (3 * n + 3).factorial / ((n + 2).factorial * (2 * n + 3).factorial) : ℕ) : ℚ) := by
  have h2C : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  rw [map_sub, h2C, PowerSeries.coeff_C_mul,
      coeff_ternarySeries_pow (by decide : 0 < 3), coeff_ternarySeries_pow (by decide : 0 < 4)]
  have h3 := raney_card_mul (r := 3) (n := n) (by decide)
  have h4 := raney_card_mul (r := 4) (n := n) (by decide)
  have h3Q : ((3 * n + 3 : ℕ) : ℚ) * (Fintype.card (GoodWalk 3 n) : ℚ) =
      3 * ((3 * n + 3).choose n : ℚ) := by exact_mod_cast h3
  have h4Q : ((3 * n + 4 : ℕ) : ℚ) * (Fintype.card (GoodWalk 4 n) : ℚ) =
      4 * ((3 * n + 4).choose n : ℚ) := by exact_mod_cast h4
  have hc3 : ((3 * n + 3).choose n : ℚ) * (n.factorial : ℚ) * ((2 * n + 3).factorial : ℚ) =
      ((3 * n + 3).factorial : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n + 3 by omega)
    have hsub : 3 * n + 3 - n = 2 * n + 3 := by omega
    rw [hsub] at this; exact_mod_cast this
  have hc4 : ((3 * n + 4).choose n : ℚ) * (n.factorial : ℚ) * ((2 * n + 4).factorial : ℚ) =
      ((3 * n + 4).factorial : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n + 4 by omega)
    have hsub : 3 * n + 4 - n = 2 * n + 4 := by omega
    rw [hsub] at this; exact_mod_cast this
  have hQ : (2 * (Fintype.card (GoodWalk 3 n) : ℚ) - (Fintype.card (GoodWalk 4 n) : ℚ)) *
      (((n + 2).factorial * (2 * n + 3).factorial : ℕ) : ℚ) =
      ((2 * (3 * n + 3).factorial : ℕ) : ℚ) := by
    have hf34 : ((3 * n + 4).factorial : ℚ) = ((3 * n + 4 : ℕ) : ℚ) * ((3 * n + 3).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ (3 * n + 3)
    have hf24 : ((2 * n + 4).factorial : ℚ) = ((2 * n + 4 : ℕ) : ℚ) * ((2 * n + 3).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ (2 * n + 3)
    have hfn2 : ((n + 2).factorial : ℚ) =
        ((n + 2 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
      have h1 : (n + 2).factorial = (n + 2) * (n + 1) * n.factorial := by
        rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n, Nat.mul_assoc]
      exact_mod_cast h1
    have hne1 : ((3 * n + 3 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne2 : ((3 * n + 4 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne3 : (n.factorial : ℚ) ≠ 0 := by positivity
    have hne4 : ((2 * n + 3).factorial : ℚ) ≠ 0 := by positivity
    have hne5 : ((2 * n + 4).factorial : ℚ) ≠ 0 := by positivity
    have hg3 : (Fintype.card (GoodWalk 3 n) : ℚ) =
        3 * ((3 * n + 3).factorial : ℚ) / (((3 * n + 3 : ℕ) : ℚ) * (n.factorial : ℚ) * ((2 * n + 3).factorial : ℚ)) := by
      field_simp [hne1, hne3, hne4]
      calc (Fintype.card (GoodWalk 3 n) : ℚ) * ((3 * n + 3 : ℕ) : ℚ) * (n.factorial : ℚ) * ((2 * n + 3).factorial : ℚ)
          = (((3 * n + 3 : ℕ) : ℚ) * (Fintype.card (GoodWalk 3 n) : ℚ)) * (n.factorial : ℚ) * ((2 * n + 3).factorial : ℚ) := by ring
        _ = 3 * ((3 * n + 3).choose n : ℚ) * (n.factorial : ℚ) * ((2 * n + 3).factorial : ℚ) := by rw [h3Q]
        _ = 3 * (((3 * n + 3).choose n : ℚ) * (n.factorial : ℚ) * ((2 * n + 3).factorial : ℚ)) := by ring
        _ = 3 * ((3 * n + 3).factorial : ℚ) := by rw [hc3]
    have hg4 : (Fintype.card (GoodWalk 4 n) : ℚ) =
        4 * ((3 * n + 3).factorial : ℚ) / ((n.factorial : ℚ) * ((2 * n + 4 : ℕ) : ℚ) * ((2 * n + 3).factorial : ℚ)) := by
      have h4c : ((3 * n + 4 : ℕ) : ℚ) * (Fintype.card (GoodWalk 4 n) : ℚ) * (n.factorial : ℚ) * ((2 * n + 4).factorial : ℚ) =
          4 * ((3 * n + 4).factorial : ℚ) := by
        calc _ = 4 * ((3 * n + 4).choose n : ℚ) * (n.factorial : ℚ) * ((2 * n + 4).factorial : ℚ) := by rw [h4Q]
          _ = 4 * (((3 * n + 4).choose n : ℚ) * (n.factorial : ℚ) * ((2 * n + 4).factorial : ℚ)) := by ring
          _ = 4 * ((3 * n + 4).factorial : ℚ) := by rw [hc4]
      rw [hf34, hf24] at h4c
      field_simp [hne3, hne4, hne5]
      have hcancel : ((3 * n + 4 : ℕ) : ℚ) * ((Fintype.card (GoodWalk 4 n) : ℚ) * (n.factorial : ℚ) * ((2 * n + 4 : ℕ) : ℚ) * ((2 * n + 3).factorial : ℚ)) =
          ((3 * n + 4 : ℕ) : ℚ) * (4 * ((3 * n + 3).factorial : ℚ)) := by linarith
      exact mul_left_cancel₀ hne2 hcancel
    rw [hg3, hg4]; push_cast; rw [hfn2]
    field_simp [hne1, hne3, hne4, hne5]
    push_cast; ring
  have hge : Fintype.card (GoodWalk 4 n) ≤ 2 * Fintype.card (GoodWalk 3 n) := by
    have hpos : (0 : ℚ) < (((n + 2).factorial * (2 * n + 3).factorial : ℕ) : ℚ) := by positivity
    have hrhs_pos : (0 : ℚ) ≤ ((2 * (3 * n + 3).factorial : ℕ) : ℚ) := by positivity
    have hdiff : (0 : ℚ) ≤ 2 * (Fintype.card (GoodWalk 3 n) : ℚ) - (Fintype.card (GoodWalk 4 n) : ℚ) := by
      nlinarith
    exact_mod_cast (sub_nonneg.mp hdiff)
  have hnat : ((2 * Fintype.card (GoodWalk 3 n) - Fintype.card (GoodWalk 4 n) : ℕ) : ℚ) =
      2 * (Fintype.card (GoodWalk 3 n) : ℚ) - (Fintype.card (GoodWalk 4 n) : ℚ) := by
    rw [Nat.cast_sub hge]; push_cast; rfl
  have hnat_mul : (n + 2).factorial * (2 * n + 3).factorial *
      (2 * Fintype.card (GoodWalk 3 n) - Fintype.card (GoodWalk 4 n)) =
      2 * (3 * n + 3).factorial := by
    have hQ' : (((n + 2).factorial * (2 * n + 3).factorial *
        (2 * Fintype.card (GoodWalk 3 n) - Fintype.card (GoodWalk 4 n)) : ℕ) : ℚ) =
        ((2 * (3 * n + 3).factorial : ℕ) : ℚ) := by
      rw [← hnat] at hQ
      push_cast at hQ ⊢
      linarith
    exact_mod_cast hQ'
  have hD_pos : 0 < (n + 2).factorial * (2 * n + 3).factorial := by positivity
  have hnat_eq : 2 * Fintype.card (GoodWalk 3 n) - Fintype.card (GoodWalk 4 n) =
      2 * (3 * n + 3).factorial / ((n + 2).factorial * (2 * n + 3).factorial) :=
    Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hD_pos) hnat_mul
  rw [← hnat_eq, hnat]

end Av1324C30aUB
