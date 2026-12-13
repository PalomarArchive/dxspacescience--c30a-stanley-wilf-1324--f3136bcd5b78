module

public import C30a.Defs
public import C30a.GreedyColoring
public import C30a.Supermartingale
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Av1324C30aUB


def isIsoRed {n : ℕ} (D : Domino n) (x : Fin n) : Prop :=
  let p := D.1.1
  let k := D.1.2.val
  let v := (p x).val
  v < k ∧
  (∀ hv : 0 < v, ¬ (p.symm ⟨v - 1, by have := (p x).isLt; omega⟩ < x)) ∧
  (∀ hv : v + 1 < k, ¬ (x < p.symm ⟨v + 1, by have := D.1.2.isLt; omega⟩))

def isIsoBlue {n : ℕ} (D : Domino n) (x : Fin n) : Prop :=
  let p := D.1.1
  let k := D.1.2.val
  let v := (p x).val
  k ≤ v ∧
  (∀ hv : k < v, ¬ (p.symm ⟨v - 1, by have := (p x).isLt; omega⟩ < x)) ∧
  (∀ hv : v + 1 < n, ¬ (x < p.symm ⟨v + 1, hv⟩))

instance {n : ℕ} (D : Domino n) (x : Fin n) : Decidable (isIsoRed D x) := by
  unfold isIsoRed; infer_instance

instance {n : ℕ} (D : Domino n) (x : Fin n) : Decidable (isIsoBlue D x) := by
  unfold isIsoBlue; infer_instance

def isoRedSet {n : ℕ} (D : Domino n) : Finset (Fin n) :=
  Finset.univ.filter (isIsoRed D)

def isoBlueSet {n : ℕ} (D : Domino n) : Finset (Fin n) :=
  Finset.univ.filter (isIsoBlue D)

def isoSet {n : ℕ} (D : Domino n) : Finset (Fin n) :=
  isoRedSet D ∪ isoBlueSet D

theorem disjoint_isoRed_isoBlue {n : ℕ} (D : Domino n) :
    Disjoint (isoRedSet D) (isoBlueSet D) := by
  rw [Finset.disjoint_left]
  intro x hr hb
  simp only [isoRedSet, isoBlueSet, Finset.mem_filter, Finset.mem_univ, true_and,
             isIsoRed, isIsoBlue] at hr hb
  omega

theorem redWord_getD_true_iff {n : ℕ} (D : Domino n) {r : ℕ} (hr : r < D.1.2.val) :
    (redWord D).getD r false = true ↔
      ∃ hr0 : 0 < r, D.1.1.symm ⟨r - 1, by have := D.1.2.isLt; omega⟩ < D.1.1.symm ⟨r, by have := D.1.2.isLt; omega⟩ := by
  let p := D.1.1
  let k := D.1.2.val
  have hrn : r < n := by have := D.1.2.isLt; omega
  have hget : (redWord D).getD r false =
      decide (∃ v : Fin n, v.val < r ∧ p.symm v < p.symm ⟨r, hrn⟩) := by
    unfold redWord
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
               Option.map_some, Option.getD_some, hrn, ↓reduceDIte, p]
  rw [hget, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hvr, hvlt⟩
    have hr0 : 0 < r := by omega
    refine ⟨hr0, ?_⟩
    by_contra hge
    have hprev : p.symm ⟨r, hrn⟩ < p.symm ⟨r - 1, by omega⟩ :=
      lt_of_le_of_ne (not_lt.mp hge) (fun heq => by
        have := congrArg Fin.val (p.symm.injective heq); simp at this; omega)
    have hvlt_r1 : v.val < r - 1 := by
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hvr) with h | heq
      · exact h
      · exfalso
        have hveq : v = ⟨r - 1, by omega⟩ := Fin.ext heq
        rw [hveq] at hvlt
        exact lt_asymm hvlt hprev
    have h132 := D.2.2.1 (p.symm v) (p.symm ⟨r, hrn⟩) (p.symm ⟨r - 1, by omega⟩) hvlt hprev
      (by simp [p]; omega) (by simp [p]; exact hr) (by simp [p]; omega)
    exact h132 ⟨by simp [p, Fin.lt_def]; exact hvlt_r1, by simp [p, Fin.lt_def]; omega⟩
  · rintro ⟨hr0, hlt⟩
    exact ⟨⟨r - 1, by omega⟩, by simp; omega, hlt⟩

theorem blueWord_getD_false_iff {n : ℕ} (D : Domino n) {b : ℕ} (hb : b < n - D.1.2.val) :
    (blueWord D).getD b true = false ↔
      ∃ hbn : D.1.2.val + b + 1 < n,
        D.1.1.symm ⟨D.1.2.val + b, by omega⟩ < D.1.1.symm ⟨D.1.2.val + b + 1, hbn⟩ := by
  let p := D.1.1
  let k := D.1.2.val
  have hlt_n : k + b < n := by omega
  have hget : (blueWord D).getD b true =
      !decide (∃ v : Fin n, k + b < v.val ∧ p.symm ⟨k + b, hlt_n⟩ < p.symm v) := by
    unfold blueWord
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb,
               Option.map_some, Option.getD_some, hlt_n, ↓reduceDIte, p, k]
  rw [hget, Bool.not_eq_false', decide_eq_true_eq]
  constructor
  · rintro ⟨v, hbv, hvlt⟩
    have hbn : k + b + 1 < n := by have := v.isLt; omega
    refine ⟨hbn, ?_⟩
    by_contra hge
    have hnext : p.symm ⟨k + b + 1, hbn⟩ < p.symm ⟨k + b, hlt_n⟩ :=
      lt_of_le_of_ne (not_lt.mp hge) (fun heq => by
        have := congrArg Fin.val (p.symm.injective heq); simp at this)
    have h1_lt_v : k + b + 1 < v.val := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hbv) with h | heq
      · exact h
      · exfalso
        have hveq : v = ⟨k + b + 1, hbn⟩ := Fin.ext heq.symm
        rw [hveq] at hvlt
        exact lt_asymm hvlt hnext
    have h213 := D.2.2.2 (p.symm ⟨k + b + 1, hbn⟩) (p.symm ⟨k + b, hlt_n⟩) (p.symm v) hnext hvlt
      (by simp [p, k]; omega) (by simp [p, k]) (by simp [p]; omega)
    exact h213 ⟨by simp [p, k, Fin.lt_def], by simp [p, k, Fin.lt_def]; exact h1_lt_v⟩
  · rintro ⟨hbn, hlt⟩
    exact ⟨⟨k + b + 1, hbn⟩, by simp, hlt⟩

theorem countAA_eq_card : ∀ (u : List Bool),
    countAA u = ((Finset.range u.length).filter (fun i =>
      u.getD i false = false ∧ u.getD (i + 1) false = false)).card
  | [] => by simp [countAA]
  | u0 :: us => by
    rw [countAA_cons, countAA_eq_card us, List.length_cons, Finset.range_add_one]
    let S := (Finset.range (us.length + 1)).filter (fun i =>
      (u0 :: us).getD i false = false ∧ (u0 :: us).getD (i + 1) false = false)
    let T := (Finset.range us.length).filter (fun i =>
      us.getD i false = false ∧ us.getD (i + 1) false = false)
    have hT_img : (T.image (· + 1)).card = T.card :=
      Finset.card_image_of_injective T (fun _ _ h => by omega)
    rw [← Finset.range_add_one]
    change T.card + (if !u0 && !(us.getD 0 false) then 1 else 0) = S.card
    by_cases h0 : (!u0 && !(us.getD 0 false)) = true
    · simp only [h0, ↓reduceIte]
      have hS_eq : S = insert 0 (T.image (· + 1)) := by
        ext i; simp only [S, T, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        cases i with
        | zero =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
          simp only [Nat.zero_lt_succ, true_and, true_or, iff_true]
          exact ⟨by rw [List.getD_cons_zero]; exact h0.1,
                 by rw [List.getD_cons_succ]; exact h0.2⟩
        | succ j =>
          simp only [List.getD_cons_succ, Nat.succ_lt_succ_iff, Nat.succ.injEq,
                     Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
          constructor
          · intro h; exact ⟨j, h, rfl⟩
          · rintro ⟨a, ha, heq⟩; subst heq; exact ha
      rw [hS_eq, Finset.card_insert_of_notMem (by simp), hT_img, add_comm]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hS_eq : S = T.image (· + 1) := by
        ext i; simp only [S, T, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        cases i with
        | zero =>
          simp only [Nat.zero_lt_succ, true_and, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                     exists_false, iff_false]
          rintro ⟨hu0, hus0⟩
          rw [List.getD_cons_zero] at hu0
          rw [List.getD_cons_succ] at hus0
          exact h0 (by rw [hu0, hus0]; rfl)
        | succ j =>
          simp only [List.getD_cons_succ, Nat.succ_lt_succ_iff, Nat.succ.injEq]
          constructor
          · intro h; exact ⟨j, h, rfl⟩
          · rintro ⟨a, ha, heq⟩; subst heq; exact ha
      rw [hS_eq, hT_img]

theorem countDD_eq_card : ∀ (v : List Bool),
    countDD v = ((Finset.range v.length).filter (fun i =>
      v.getD i true = true ∧ v.getD (i + 1) true = true)).card
  | [] => by simp [countDD]
  | v0 :: vs => by
    rw [countDD_cons, countDD_eq_card vs, List.length_cons]
    let S := (Finset.range (vs.length + 1)).filter (fun i =>
      (v0 :: vs).getD i true = true ∧ (v0 :: vs).getD (i + 1) true = true)
    let T := (Finset.range vs.length).filter (fun i =>
      vs.getD i true = true ∧ vs.getD (i + 1) true = true)
    have hT_img : (T.image (· + 1)).card = T.card :=
      Finset.card_image_of_injective T (fun _ _ h => by omega)
    change T.card + (if v0 && vs.getD 0 true then 1 else 0) = S.card
    by_cases h0 : (v0 && vs.getD 0 true) = true
    · simp only [h0, ↓reduceIte]
      have hS_eq : S = insert 0 (T.image (· + 1)) := by
        ext i; simp only [S, T, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        cases i with
        | zero =>
          simp only [Bool.and_eq_true] at h0
          simp only [Nat.zero_lt_succ, true_and, true_or, iff_true]
          exact ⟨by rw [List.getD_cons_zero]; exact h0.1,
                 by rw [List.getD_cons_succ]; exact h0.2⟩
        | succ j =>
          simp only [List.getD_cons_succ, Nat.succ_lt_succ_iff, Nat.succ.injEq,
                     Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
          constructor
          · intro h; exact ⟨j, h, rfl⟩
          · rintro ⟨a, ha, heq⟩; subst heq; exact ha
      rw [hS_eq, Finset.card_insert_of_notMem (by simp), hT_img, add_comm]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hS_eq : S = T.image (· + 1) := by
        ext i; simp only [S, T, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        cases i with
        | zero =>
          simp only [Nat.zero_lt_succ, true_and, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                     exists_false, iff_false]
          rintro ⟨hv0, hvs0⟩
          rw [List.getD_cons_zero] at hv0
          rw [List.getD_cons_succ] at hvs0
          exact h0 (by rw [hv0, hvs0]; rfl)
        | succ j =>
          simp only [List.getD_cons_succ, Nat.succ_lt_succ_iff, Nat.succ.injEq]
          constructor
          · intro h; exact ⟨j, h, rfl⟩
          · rintro ⟨a, ha, heq⟩; subst heq; exact ha
      rw [hS_eq, hT_img]

theorem countAA_redWord_eq {n : ℕ} (D : Domino n) :
    countAA (redWord D) = (isoRedSet D).card := by
  rw [countAA_eq_card, redWord_length]
  apply Finset.card_bij (fun r hr =>
    D.1.1.symm ⟨r, lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (Nat.le_of_lt_succ D.1.2.isLt)⟩)
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_lt, hr0, hr1⟩
    have hrk : r < D.1.2.val := Finset.mem_range.mp hr_lt
    simp only [isoRedSet, Finset.mem_filter, Finset.mem_univ, true_and, isIsoRed]
    refine ⟨by simp [hrk], ?_, ?_⟩
    · intro hpos hlt
      have hpos' : 0 < r := by simpa using hpos
      have ht := (redWord_getD_true_iff D hrk).mpr ⟨hpos', by simpa using hlt⟩
      rw [hr0] at ht; exact Bool.false_ne_true ht
    · intro hr1k hlt
      have hr1k' : r + 1 < D.1.2.val := by simpa using hr1k
      have ht := (redWord_getD_true_iff D hr1k').mpr ⟨by omega, by simpa using hlt⟩
      rw [hr1] at ht; exact Bool.false_ne_true ht
  · intro r₁ _ r₂ _ h
    have := congrArg Fin.val (D.1.1.symm.injective h); simpa using this
  · intro x hx
    simp only [isoRedSet, Finset.mem_filter, Finset.mem_univ, true_and, isIsoRed] at hx
    rcases hx with ⟨hvk, hnoR, hnoL⟩
    refine ⟨(D.1.1 x).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvk, ?_, ?_⟩, by simp⟩
    · cases h : (redWord D).getD (D.1.1 x).val false
      · rfl
      · exfalso
        rcases (redWord_getD_true_iff D hvk).mp h with ⟨hpos, hlt⟩
        exact hnoR hpos (by simpa using hlt)
    · by_cases hlt1 : (D.1.1 x).val + 1 < D.1.2.val
      · cases h : (redWord D).getD ((D.1.1 x).val + 1) false
        · rfl
        · exfalso
          rcases (redWord_getD_true_iff D hlt1).mp h with ⟨_, hlt⟩
          exact hnoL hlt1 (by simpa using hlt)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [redWord_length]; omega)]; rfl

theorem countDD_blueWord_le {n : ℕ} (D : Domino n) :
    countDD (blueWord D) ≤ (isoBlueSet D).card + 1 := by
  rw [countDD_eq_card, blueWord_length]
  let S := (Finset.range (n - D.1.2.val)).filter (fun b =>
    (blueWord D).getD b true = true ∧ (blueWord D).getD (b + 1) true = true)
  let S_int := S.filter (fun b => b + 1 < n - D.1.2.val)
  let S_end := S.filter (fun b => ¬ (b + 1 < n - D.1.2.val))
  have hsplit : S.card = S_int.card + S_end.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext b; simp only [S_int, S_end, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro b h1 h2
      simp only [S_int, S_end, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hend_le : S_end.card ≤ 1 := by
    have hsub : S_end ⊆ {n - D.1.2.val - 1} := by
      intro b hb
      simp only [S_end, S, Finset.mem_filter, Finset.mem_range] at hb
      simp only [Finset.mem_singleton]; omega
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hint_le : S_int.card ≤ (isoBlueSet D).card := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hemp : S_int = ∅ := by
        ext b; simp [S_int, S]
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · apply Finset.card_le_card_of_injOn (fun b =>
        if h : D.1.2.val + b + 1 < n then D.1.1.symm ⟨D.1.2.val + b + 1, h⟩
        else D.1.1.symm ⟨0, hn_pos⟩)
      · intro b hb
        simp only [Finset.mem_coe, S_int, S, Finset.mem_filter, Finset.mem_range] at hb
        rcases hb with ⟨⟨hb_lt, hb0, hb1⟩, hb1_lt⟩
        have hbn : D.1.2.val + b + 1 < n := by omega
        simp only [hbn, ↓reduceDIte, Finset.mem_coe, isoBlueSet, Finset.mem_filter,
                   Finset.mem_univ, true_and, isIsoBlue]
        refine ⟨by simp; omega, ?_, ?_⟩
        · intro _ hlt
          have hf := (blueWord_getD_false_iff D hb_lt).mpr ⟨hbn, by simpa using hlt⟩
          rw [hb0] at hf; exact Bool.false_ne_true hf.symm
        · intro hbn2 hlt
          have hbn2' : D.1.2.val + (b + 1) + 1 < n := by simp at hbn2; omega
          have hlt' : D.1.1.symm ⟨D.1.2.val + (b + 1), by omega⟩ < D.1.1.symm ⟨D.1.2.val + (b + 1) + 1, hbn2'⟩ := by
            have h1 : (⟨D.1.2.val + (b + 1), by omega⟩ : Fin n) = ⟨D.1.2.val + b + 1, hbn⟩ := Fin.ext (by dsimp only; omega)
            have h2 : (⟨D.1.2.val + (b + 1) + 1, hbn2'⟩ : Fin n) =
                ⟨(D.1.1 (D.1.1.symm ⟨D.1.2.val + b + 1, hbn⟩)).val + 1, hbn2⟩ := Fin.ext (by simp; omega)
            rw [h1, h2]; exact hlt
          have hf := (blueWord_getD_false_iff D hb1_lt).mpr ⟨hbn2', hlt'⟩
          rw [hb1] at hf; exact Bool.false_ne_true hf.symm
      · intro b₁ hb₁ b₂ hb₂ heq
        simp only [Finset.mem_coe, S_int, S, Finset.mem_filter, Finset.mem_range] at hb₁ hb₂
        have h1 : D.1.2.val + b₁ + 1 < n := by omega
        have h2 : D.1.2.val + b₂ + 1 < n := by omega
        simp only [h1, h2, ↓reduceDIte] at heq
        have := congrArg Fin.val (D.1.1.symm.injective heq); simp at this; omega
  change S.card ≤ (isoBlueSet D).card + 1
  omega

theorem countAA_add_countDD_le_iso {n : ℕ} (D : Domino n) :
    countAA (redWord D) + countDD (blueWord D) ≤ (isoSet D).card + 1 := by
  rw [isoSet, Finset.card_union_of_disjoint (disjoint_isoRed_isoBlue D), countAA_redWord_eq]
  have := countDD_blueWord_le D
  omega


theorem perm_eq_of_lt_iff {n : ℕ} {p₁ p₂ : Equiv.Perm (Fin n)}
    (h : ∀ x y : Fin n, p₁ x < p₁ y ↔ p₂ x < p₂ y) : p₁ = p₂ := by
  ext x
  have hcard : ∀ (p : Equiv.Perm (Fin n)) (x : Fin n),
      (Finset.univ.filter (fun y => p y < p x)).card = (p x).val := by
    intro p x
    rw [← Finset.card_range (p x).val]
    apply Finset.card_bij (fun y _ => (p y).val)
    · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
    · intro y₁ _ y₂ _ heq; exact p.injective (Fin.ext heq)
    · intro v hv
      have hvn : v < n := lt_trans (Finset.mem_range.mp hv) (p x).isLt
      exact ⟨p.symm ⟨v, hvn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def, Finset.mem_range.mp hv]⟩, by simp⟩
  have h1 := hcard p₁ x
  have h2 := hcard p₂ x
  have hfeq : Finset.univ.filter (fun y => p₁ y < p₁ x) = Finset.univ.filter (fun y => p₂ y < p₂ x) := by
    ext y; simp [h y x]
  rw [hfeq] at h1; omega

theorem isoRed_ltrMin {n : ℕ} {D : Domino n} {x : Fin n} (hx : isIsoRed D x)
    {z : Fin n} (_hz_red : (D.1.1 z).val < D.1.2.val) (hzx : z < x) :
    D.1.1 x < D.1.1 z := by
  by_contra hge
  have hlt : D.1.1 z < D.1.1 x := lt_of_le_of_ne (not_lt.mp hge) (fun heq => by
    exact ne_of_lt hzx (D.1.1.injective heq))
  have hr_true : (redWord D).getD (D.1.1 x).val false = true := by
    unfold redWord
    have hxk : (D.1.1 x).val < D.1.2.val := hx.1
    have hxn : (D.1.1 x).val < n := (D.1.1 x).isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hxk,
               Option.map_some, Option.getD_some, hxn, ↓reduceDIte, decide_eq_true_eq]
    exact ⟨D.1.1 z, hlt, by simpa using hzx⟩
  rcases (redWord_getD_true_iff D hx.1).mp hr_true with ⟨hpos, hprev⟩
  exact hx.2.1 hpos (by simpa using hprev)

theorem isoRed_gap_empty {n : ℕ} {D : Domino n} {x y : Fin n}
    (hx : isIsoRed D x) (hy_red : (D.1.1 y).val < D.1.2.val)
    (hxy : x < y) (hpy : D.1.1 x < D.1.1 y) :
    ∃ z : Fin n, z < x ∧ (D.1.1 z).val < D.1.2.val ∧ D.1.1 z < D.1.1 y := by
  let W := (Finset.range D.1.2.val).filter (fun w =>
    (D.1.1 x).val < w ∧ ∃ hw : w < n, x < D.1.1.symm ⟨w, hw⟩)
  have hW_ne : W.Nonempty := ⟨(D.1.1 y).val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hy_red, hpy, (D.1.1 y).isLt, by simpa using hxy⟩⟩
  let w := W.min' hW_ne
  have hw_mem : w ∈ W := Finset.min'_mem W hW_ne
  rcases Finset.mem_filter.mp hw_mem with ⟨hw_rng, hxw, hwn, hx_lt_w⟩
  have hwk : w < D.1.2.val := Finset.mem_range.mp hw_rng
  have hw_le_y : w ≤ (D.1.1 y).val :=
    Finset.min'_le W (D.1.1 y).val (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hy_red, hpy, (D.1.1 y).isLt, by simpa using hxy⟩)
  have hw_ne_succ : w ≠ (D.1.1 x).val + 1 := by
    intro heq
    have h1k : (D.1.1 x).val + 1 < D.1.2.val := by omega
    exact hx.2.2 h1k (by simpa [heq] using hx_lt_w)
  have hw_ge2 : (D.1.1 x).val + 2 ≤ w := by omega
  let z := D.1.1.symm ⟨w - 1, by omega⟩
  have hz_not_gt : ¬ (x < z) := by
    intro hxz
    have hw1_mem : w - 1 ∈ W := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hxz⟩
    have := Finset.min'_le W (w - 1) hw1_mem
    omega
  have hz_ne_x : z ≠ x := fun heq => by
    have := congrArg (fun a => (D.1.1 a).val) heq; simp [z] at this; omega
  have hzx : z < x := lt_of_le_of_ne (not_lt.mp hz_not_gt) hz_ne_x
  refine ⟨z, hzx, by simp [z]; omega, ?_⟩
  simp [Fin.lt_def, z]; omega

theorem isoRed_lt_iff_nonDel {n : ℕ} {D : Domino n} {S : Finset (Fin n)} (hS : S ⊆ isoSet D) :
    ∀ (x₁ : Fin n), x₁ ∈ S → (D.1.1 x₁).val < D.1.2.val →
      ∀ (x₂ : Fin n), x₁ < x₂ → x₂ ∉ S → (D.1.1 x₂).val < D.1.2.val →
        (D.1.1 x₁ < D.1.1 x₂ ↔
          ∃ z : Fin n, z < x₁ ∧ z ∉ S ∧ (D.1.1 z).val < D.1.2.val ∧ D.1.1 z < D.1.1 x₂) := by
  suffices h : ∀ (v : ℕ) (x₁ : Fin n), x₁.val = v → x₁ ∈ S → (D.1.1 x₁).val < D.1.2.val →
      ∀ (x₂ : Fin n), x₁ < x₂ → x₂ ∉ S → (D.1.1 x₂).val < D.1.2.val →
        (D.1.1 x₁ < D.1.1 x₂ ↔
          ∃ z : Fin n, z < x₁ ∧ z ∉ S ∧ (D.1.1 z).val < D.1.2.val ∧ D.1.1 z < D.1.1 x₂) by
    intro x₁; exact h x₁.val x₁ rfl
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro x₁ hv hx₁S hx₁R x₂ hx₁₂ hx₂nS hx₂R
    have hx₁_iso : isIsoRed D x₁ := by
      have hm := hS hx₁S
      simp only [isoSet, Finset.mem_union, isoRedSet, isoBlueSet, Finset.mem_filter,
                 Finset.mem_univ, true_and] at hm
      rcases hm with hr | hb
      · exact hr
      · exfalso; have := hb.1; omega
    constructor
    · intro hlt
      rcases isoRed_gap_empty hx₁_iso hx₂R hx₁₂ hlt with ⟨z, hzx₁, hzR, hzy⟩
      by_cases hzS : z ∈ S
      · have hzv : z.val < v := by rw [← hv]; exact hzx₁
        rcases (ih z.val hzv z rfl hzS hzR x₂ (lt_trans hzx₁ hx₁₂) hx₂nS hx₂R).mp hzy with
          ⟨z', hz'z, hz'nS, hz'R, hz'y⟩
        exact ⟨z', lt_trans hz'z hzx₁, hz'nS, hz'R, hz'y⟩
      · exact ⟨z, hzx₁, hzS, hzR, hzy⟩
    · rintro ⟨z, hzx₁, _, hzR, hzy⟩
      exact lt_trans (isoRed_ltrMin hx₁_iso hzR hzx₁) hzy

theorem isoBlue_rtlMax {n : ℕ} {D : Domino n} {x : Fin n} (hx : isIsoBlue D x)
    {z : Fin n} (_hz_blue : D.1.2.val ≤ (D.1.1 z).val) (hxz : x < z) :
    D.1.1 z < D.1.1 x := by
  by_contra hge
  have hlt : D.1.1 x < D.1.1 z := lt_of_le_of_ne (not_lt.mp hge) (fun heq => by
    exact ne_of_lt hxz (D.1.1.injective heq))
  have hb_lt : (D.1.1 x).val - D.1.2.val < n - D.1.2.val := by
    have := (D.1.1 x).isLt; have := hx.1; omega
  have hb_false : (blueWord D).getD ((D.1.1 x).val - D.1.2.val) true = false := by
    unfold blueWord
    have hadd : D.1.2.val + ((D.1.1 x).val - D.1.2.val) = (D.1.1 x).val := by have := hx.1; omega
    have hxn : D.1.2.val + ((D.1.1 x).val - D.1.2.val) < n := by rw [hadd]; exact (D.1.1 x).isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb_lt,
               Option.map_some, Option.getD_some, hxn, ↓reduceDIte, Bool.not_eq_false', decide_eq_true_eq]
    refine ⟨D.1.1 z, by rw [hadd]; exact hlt, ?_⟩
    have hx_eq : D.1.1.symm ⟨D.1.2.val + ((D.1.1 x).val - D.1.2.val), hxn⟩ = x := by
      apply D.1.1.injective; simp [hadd]
    rw [hx_eq]; simpa using hxz
  rcases (blueWord_getD_false_iff D hb_lt).mp hb_false with ⟨hbn, hnext⟩
  have hadd : D.1.2.val + ((D.1.1 x).val - D.1.2.val) = (D.1.1 x).val := by have := hx.1; omega
  have hxn1 : (D.1.1 x).val + 1 < n := by omega
  have hx_eq : D.1.1.symm ⟨D.1.2.val + ((D.1.1 x).val - D.1.2.val), by omega⟩ = x := by
    apply D.1.1.injective; simp [hadd]
  have hx1_eq : D.1.1.symm ⟨D.1.2.val + ((D.1.1 x).val - D.1.2.val) + 1, hbn⟩ = D.1.1.symm ⟨(D.1.1 x).val + 1, hxn1⟩ := by
    congr 1; ext; dsimp; omega
  rw [hx_eq, hx1_eq] at hnext
  exact hx.2.2 hxn1 hnext

theorem isoBlue_gap_empty {n : ℕ} {D : Domino n} {x y : Fin n}
    (hx : isIsoBlue D x) (hy_blue : D.1.2.val ≤ (D.1.1 y).val)
    (hyx : y < x) (hpy : D.1.1 y < D.1.1 x) :
    ∃ z : Fin n, x < z ∧ D.1.2.val ≤ (D.1.1 z).val ∧ D.1.1 y < D.1.1 z := by
  let W := (Finset.range n).filter (fun w =>
    D.1.2.val ≤ w ∧ w < (D.1.1 x).val ∧ ∃ hw : w < n, D.1.1.symm ⟨w, hw⟩ < x)
  have hW_ne : W.Nonempty := ⟨(D.1.1 y).val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (D.1.1 y).isLt, hy_blue, hpy, (D.1.1 y).isLt, by simpa using hyx⟩⟩
  let w := W.max' hW_ne
  have hw_mem : w ∈ W := Finset.max'_mem W hW_ne
  rcases Finset.mem_filter.mp hw_mem with ⟨_, hwk, hwx, hwn, hw_lt_x⟩
  have hy_le_w : (D.1.1 y).val ≤ w :=
    Finset.le_max' W (D.1.1 y).val (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (D.1.1 y).isLt, hy_blue, hpy, (D.1.1 y).isLt, by simpa using hyx⟩)
  have hw_ne_pred : w + 1 ≠ (D.1.1 x).val := by
    intro heq
    have hkx : D.1.2.val < (D.1.1 x).val := by omega
    have hpred : w = (D.1.1 x).val - 1 := by omega
    exact hx.2.1 hkx (by simpa [hpred] using hw_lt_x)
  have hw_lt2 : w + 2 ≤ (D.1.1 x).val := by omega
  have hw1n : w + 1 < n := by have := (D.1.1 x).isLt; omega
  let z := D.1.1.symm ⟨w + 1, hw1n⟩
  have hz_not_lt : ¬ (z < x) := by
    intro hzx
    have hw1_mem : w + 1 ∈ W := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hw1n, by omega, by omega, hw1n, hzx⟩
    have := Finset.le_max' W (w + 1) hw1_mem
    omega
  have hz_ne_x : z ≠ x := fun heq => by
    have := congrArg (fun a => (D.1.1 a).val) heq; simp [z] at this; omega
  have hxz : x < z := lt_of_le_of_ne (not_lt.mp hz_not_lt) hz_ne_x.symm
  refine ⟨z, hxz, by simp [z]; omega, ?_⟩
  simp [Fin.lt_def, z]; omega

theorem isoBlue_lt_iff_nonDel {n : ℕ} {D : Domino n} {S : Finset (Fin n)} (hS : S ⊆ isoSet D) :
    ∀ (d : ℕ) (x₂ : Fin n), n - 1 - x₂.val = d → x₂ ∈ S → D.1.2.val ≤ (D.1.1 x₂).val →
      ∀ (x₁ : Fin n), x₁ < x₂ → x₁ ∉ S → D.1.2.val ≤ (D.1.1 x₁).val →
        (D.1.1 x₁ < D.1.1 x₂ ↔
          ∃ z : Fin n, x₂ < z ∧ z ∉ S ∧ D.1.2.val ≤ (D.1.1 z).val ∧ D.1.1 x₁ < D.1.1 z) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x₂ hd hx₂S hx₂B x₁ hx₁₂ hx₁nS hx₁B
    have hx₂_iso : isIsoBlue D x₂ := by
      have hm := hS hx₂S
      simp only [isoSet, Finset.mem_union, isoRedSet, isoBlueSet, Finset.mem_filter,
                 Finset.mem_univ, true_and] at hm
      rcases hm with hr | hb
      · exfalso; have := hr.1; omega
      · exact hb
    constructor
    · intro hlt
      rcases isoBlue_gap_empty hx₂_iso hx₁B hx₁₂ hlt with ⟨z, hx₂z, hzB, hyz⟩
      by_cases hzS : z ∈ S
      · have hdz : n - 1 - z.val < d := by have := z.isLt; have := x₂.isLt; omega
        rcases (ih (n - 1 - z.val) hdz z rfl hzS hzB x₁ (lt_trans hx₁₂ hx₂z) hx₁nS hx₁B).mp hyz with
          ⟨z', hzz', hz'nS, hz'B, hz'y⟩
        exact ⟨z', lt_trans hx₂z hzz', hz'nS, hz'B, hz'y⟩
      · exact ⟨z, hx₂z, hzS, hzB, hyz⟩
    · rintro ⟨z, hx₂z, _, hzB, hyz⟩
      exact lt_trans hyz (isoBlue_rtlMax hx₂_iso hzB hx₂z)

noncomputable def deleteSubsetPerm {n m : ℕ} (D : Domino n) (S : Finset (Fin n))
    (hm : (Finset.univ \ S).card = m) : Equiv.Perm (Fin m) :=
  let remX := Finset.univ \ S
  let remY := remX.image D.1.1
  let hmY : remY.card = m := (Finset.card_image_of_injective _ D.1.1.injective).trans hm
  let eX : Fin m ≃o remX := remX.orderIsoOfFin hm
  let eY : Fin m ≃o remY := remY.orderIsoOfFin hmY
  let f : Fin m → Fin m := fun j =>
    eY.symm ⟨D.1.1 (eX j).1, Finset.mem_image_of_mem D.1.1 (eX j).2⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j hij => by
      have h1 := eY.symm.injective hij
      have h2 : D.1.1 (eX i).1 = D.1.1 (eX j).1 := congrArg Subtype.val h1
      exact eX.injective (Subtype.ext (D.1.1.injective h2)), rfl⟩)

theorem deleteSubsetPerm_lt_iff {n m : ℕ} (D : Domino n) (S : Finset (Fin n))
    (hm : (Finset.univ \ S).card = m) (i j : Fin m) :
    deleteSubsetPerm D S hm i < deleteSubsetPerm D S hm j ↔
      D.1.1 ((Finset.univ \ S).orderIsoOfFin hm i).1 < D.1.1 ((Finset.univ \ S).orderIsoOfFin hm j).1 := by
  have hmY : ((Finset.univ \ S).image D.1.1).card = m :=
    (Finset.card_image_of_injective _ D.1.1.injective).trans hm
  unfold deleteSubsetPerm
  dsimp only
  change ((Finset.univ \ S).image D.1.1 |>.orderIsoOfFin hmY).symm _ <
         ((Finset.univ \ S).image D.1.1 |>.orderIsoOfFin hmY).symm _ ↔ _
  rw [OrderIso.lt_iff_lt]; rfl

noncomputable def deleteSubset {n m : ℕ} (D : Domino n) (S : Finset (Fin n))
    (hm : (Finset.univ \ S).card = m) : Domino m := by
  let remX := Finset.univ \ S
  let eX : Fin m ≃o remX := remX.orderIsoOfFin hm
  let p' : Equiv.Perm (Fin m) := deleteSubsetPerm D S hm
  have hp'_lt : ∀ i j : Fin m, p' i < p' j ↔ D.1.1 (eX i).1 < D.1.1 (eX j).1 :=
    deleteSubsetPerm_lt_iff D S hm
  let redRem := remX.filter (fun x => (D.1.1 x).val < D.1.2.val)
  let k' : Fin (m + 1) := ⟨redRem.card, Nat.lt_succ_of_le (hm ▸ Finset.card_le_card (Finset.filter_subset _ _))⟩
  have hk'_iff : ∀ j : Fin m, (p' j).val < k'.val ↔ (D.1.1 (eX j).1).val < D.1.2.val := by
    intro j
    have hrank : ∀ a : Fin m, (Finset.univ.filter (fun i : Fin m => p' i < p' a)).card = (p' a).val := by
      intro a
      rw [← Finset.card_range (p' a).val]
      apply Finset.card_bij (fun i _ => (p' i).val)
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ heq; exact p'.injective (Fin.ext heq)
      · intro v hv
        have hvm : v < m := lt_trans (Finset.mem_range.mp hv) (p' a).isLt
        exact ⟨p'.symm ⟨v, hvm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def, Finset.mem_range.mp hv]⟩, by simp⟩
    have hred_card : k'.val = (Finset.univ.filter (fun i : Fin m => (D.1.1 (eX i).1).val < D.1.2.val)).card := by
      change redRem.card = _
      symm
      apply Finset.card_bij (fun i _ => (eX i).1)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨(eX i).2, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ heq; exact eX.injective (Subtype.ext heq)
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxrem, hxlt⟩
        exact ⟨eX.symm ⟨x, hxrem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxlt⟩, by simp⟩
    rw [← hrank j, hred_card]
    constructor
    · intro hlt
      by_contra hge
      have hsub : Finset.univ.filter (fun i : Fin m => (D.1.1 (eX i).1).val < D.1.2.val) ⊆
          Finset.univ.filter (fun i : Fin m => p' i < p' j) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hp'_lt]; exact Fin.lt_def.mpr (by omega)
      have := Finset.card_le_card hsub; omega
    · intro hlt
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩, by simp⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hp'_lt] at hi; exact lt_trans hi hlt
  have h1324' : Avoids1324 p' := by
    intro a b c d hab hbc hcd ⟨hac, hcb, hbd⟩
    rw [hp'_lt] at hac hcb hbd
    exact D.2.1 (eX a).1 (eX b).1 (eX c).1 (eX d).1 (eX.strictMono hab) (eX.strictMono hbc) (eX.strictMono hcd) ⟨hac, hcb, hbd⟩
  have h132' : Avoids132 p' (fun i => (p' i).val < k'.val) := by
    intro a b c hab hbc ha hb hc ⟨hac, hcb⟩
    rw [hk'_iff] at ha hb hc
    rw [hp'_lt] at hac hcb
    exact D.2.2.1 (eX a).1 (eX b).1 (eX c).1 (eX.strictMono hab) (eX.strictMono hbc) ha hb hc ⟨hac, hcb⟩
  have h213' : Avoids213 p' (fun i => k'.val ≤ (p' i).val) := by
    intro a b c hab hbc ha hb hc ⟨hba, hac⟩
    have ha' : D.1.2.val ≤ (D.1.1 (eX a).1).val := by have := (hk'_iff a).not.mp (by omega); omega
    have hb' : D.1.2.val ≤ (D.1.1 (eX b).1).val := by have := (hk'_iff b).not.mp (by omega); omega
    have hc' : D.1.2.val ≤ (D.1.1 (eX c).1).val := by have := (hk'_iff c).not.mp (by omega); omega
    rw [hp'_lt] at hba hac
    exact D.2.2.2 (eX a).1 (eX b).1 (eX c).1 (eX.strictMono hab) (eX.strictMono hbc) ha' hb' hc' ⟨hba, hac⟩
  exact ⟨(p', k'), h1324', h132', h213'⟩

theorem deleteSubset_lt_iff {n m : ℕ} (D : Domino n) (S : Finset (Fin n))
    (hm : (Finset.univ \ S).card = m) (i j : Fin m) :
    (deleteSubset D S hm).1.1 i < (deleteSubset D S hm).1.1 j ↔
      D.1.1 ((Finset.univ \ S).orderIsoOfFin hm i).1 < D.1.1 ((Finset.univ \ S).orderIsoOfFin hm j).1 :=
  deleteSubsetPerm_lt_iff D S hm i j

theorem deleteSubset_red_iff {n m : ℕ} (D : Domino n) (S : Finset (Fin n))
    (hm : (Finset.univ \ S).card = m) (j : Fin m) :
    ((deleteSubset D S hm).1.1 j).val < (deleteSubset D S hm).1.2.val ↔
      (D.1.1 ((Finset.univ \ S).orderIsoOfFin hm j).1).val < D.1.2.val := by
  let eX := (Finset.univ \ S).orderIsoOfFin hm
  set D' := deleteSubset D S hm
  have hlt_iff := deleteSubset_lt_iff D S hm
  have hrank : (Finset.univ.filter (fun i : Fin m => D'.1.1 i < D'.1.1 j)).card = (D'.1.1 j).val := by
    rw [← Finset.card_range (D'.1.1 j).val]
    apply Finset.card_bij (fun i _ => (D'.1.1 i).val)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ heq; exact D'.1.1.injective (Fin.ext heq)
    · intro v hv
      have hvm : v < m := lt_trans (Finset.mem_range.mp hv) (D'.1.1 j).isLt
      exact ⟨D'.1.1.symm ⟨v, hvm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.lt_def, Finset.mem_range.mp hv]⟩, by simp⟩
  have hred_card : D'.1.2.val = (Finset.univ.filter (fun i : Fin m => (D.1.1 (eX i).1).val < D.1.2.val)).card := by
    change ((Finset.univ \ S).filter (fun x => (D.1.1 x).val < D.1.2.val)).card = _
    symm
    apply Finset.card_bij (fun i _ => (eX i).1)
    · intro i hi; exact Finset.mem_filter.mpr ⟨(eX i).2, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ heq; exact eX.injective (Subtype.ext heq)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxrem, hxlt⟩
      exact ⟨eX.symm ⟨x, hxrem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxlt⟩, by simp⟩
  rw [← hrank, hred_card]
  constructor
  · intro hlt
    by_contra hge
    have hsub : Finset.univ.filter (fun i : Fin m => (D.1.1 (eX i).1).val < D.1.2.val) ⊆
        Finset.univ.filter (fun i : Fin m => D'.1.1 i < D'.1.1 j) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hlt_iff i j]; dsimp only [eX] at hi; exact Fin.lt_def.mpr (by omega)
    have := Finset.card_le_card hsub; omega
  · intro hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩, by simp⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hlt_iff i j] at hi; exact lt_trans hi hlt

theorem deleteSubset_injective {n m : ℕ} {D₁ D₂ : Domino n} {S : Finset (Fin n)}
    (hm : (Finset.univ \ S).card = m)
    (hS₁ : S ⊆ isoSet D₁) (hS₂ : S ⊆ isoSet D₂)
    (hD' : deleteSubset D₁ S hm = deleteSubset D₂ S hm)
    (hRedS : S.filter (fun x => (D₁.1.1 x).val < D₁.1.2.val) =
             S.filter (fun x => (D₂.1.1 x).val < D₂.1.2.val)) :
    D₁ = D₂ := by
  let eX := (Finset.univ \ S).orderIsoOfFin hm
  have hcol : ∀ x : Fin n, (D₁.1.1 x).val < D₁.1.2.val ↔ (D₂.1.1 x).val < D₂.1.2.val := by
    intro x
    by_cases hxS : x ∈ S
    · have := Finset.ext_iff.mp hRedS x
      simpa [Finset.mem_filter, hxS] using this
    · have hxrem : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
      let j := eX.symm ⟨x, hxrem⟩
      have hjx : ((Finset.univ \ S).orderIsoOfFin hm j).1 = x := by simp [j, eX]
      have h1 := deleteSubset_red_iff D₁ S hm j
      have h2 := deleteSubset_red_iff D₂ S hm j
      rw [hjx] at h1 h2
      rw [← h1, ← h2, hD']
  have hk_eq : D₁.1.2 = D₂.1.2 := by
    have hcnt : ∀ D : Domino n, (Finset.univ.filter (fun x : Fin n => (D.1.1 x).val < D.1.2.val)).card = D.1.2.val := by
      intro D
      conv_rhs => rw [← Finset.card_range D.1.2.val]
      apply Finset.card_bij (fun x _ => (D.1.1 x).val)
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ heq; exact D.1.1.injective (Fin.ext heq)
      · intro v hv
        have hvn : v < n := lt_of_lt_of_le (Finset.mem_range.mp hv) (Nat.le_of_lt_succ D.1.2.isLt)
        exact ⟨D.1.1.symm ⟨v, hvn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_range.mp hv]⟩, by simp⟩
    apply Fin.ext
    rw [← hcnt D₁, ← hcnt D₂]
    congr 1; ext x; simp [hcol x]
  have hnonDel_lt : ∀ x y : Fin n, x ∉ S → y ∉ S → (D₁.1.1 x < D₁.1.1 y ↔ D₂.1.1 x < D₂.1.1 y) := by
    intro x y hx hy
    have hxr : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    have hyr : y ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
    let i := eX.symm ⟨x, hxr⟩
    let j := eX.symm ⟨y, hyr⟩
    have hix : ((Finset.univ \ S).orderIsoOfFin hm i).1 = x := by simp [i, eX]
    have hjy : ((Finset.univ \ S).orderIsoOfFin hm j).1 = y := by simp [j, eX]
    have h1 := deleteSubset_lt_iff D₁ S hm i j
    have h2 := deleteSubset_lt_iff D₂ S hm i j
    rw [hix, hjy] at h1 h2
    rw [← h1, ← h2, hD']
  have hlt_ordered : ∀ x₁ x₂ : Fin n, x₁ < x₂ → (D₁.1.1 x₁ < D₁.1.1 x₂ ↔ D₂.1.1 x₁ < D₂.1.1 x₂) := by
    intro x₁ x₂ hx₁₂
    by_cases h1R : (D₁.1.1 x₁).val < D₁.1.2.val <;> by_cases h2R : (D₁.1.1 x₂).val < D₁.1.2.val
    ·
      have h1R2 : (D₂.1.1 x₁).val < D₂.1.2.val := (hcol x₁).mp h1R
      have h2R2 : (D₂.1.1 x₂).val < D₂.1.2.val := (hcol x₂).mp h2R
      by_cases hx₂S : x₂ ∈ S
      · have h2iso1 : isIsoRed D₁ x₂ := by
          have hm := hS₁ hx₂S; simp only [isoSet, Finset.mem_union, isoRedSet, isoBlueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact hm.resolve_right (fun hb => by have := hb.1; omega)
        have h2iso2 : isIsoRed D₂ x₂ := by
          have hm := hS₂ hx₂S; simp only [isoSet, Finset.mem_union, isoRedSet, isoBlueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact hm.resolve_right (fun hb => by have := hb.1; omega)
        have hf1 : ¬ (D₁.1.1 x₁ < D₁.1.1 x₂) := not_lt.mpr (le_of_lt (isoRed_ltrMin h2iso1 h1R hx₁₂))
        have hf2 : ¬ (D₂.1.1 x₁ < D₂.1.1 x₂) := not_lt.mpr (le_of_lt (isoRed_ltrMin h2iso2 h1R2 hx₁₂))
        simp [hf1, hf2]
      · by_cases hx₁S : x₁ ∈ S
        · rw [isoRed_lt_iff_nonDel hS₁ x₁ hx₁S h1R x₂ hx₁₂ hx₂S h2R,
              isoRed_lt_iff_nonDel hS₂ x₁ hx₁S h1R2 x₂ hx₁₂ hx₂S h2R2]
          constructor <;> rintro ⟨z, hzx₁, hznS, hzR, hzy⟩
          · exact ⟨z, hzx₁, hznS, (hcol z).mp hzR, (hnonDel_lt z x₂ hznS hx₂S).mp hzy⟩
          · exact ⟨z, hzx₁, hznS, (hcol z).mpr hzR, (hnonDel_lt z x₂ hznS hx₂S).mpr hzy⟩
        · exact hnonDel_lt x₁ x₂ hx₁S hx₂S
    ·
      have h1R2 : (D₂.1.1 x₁).val < D₂.1.2.val := (hcol x₁).mp h1R
      have h2B2 : D₂.1.2.val ≤ (D₂.1.1 x₂).val := by have := (hcol x₂).not.mp h2R; omega
      have ht1 : D₁.1.1 x₁ < D₁.1.1 x₂ := Fin.lt_def.mpr (by omega)
      have ht2 : D₂.1.1 x₁ < D₂.1.1 x₂ := Fin.lt_def.mpr (by omega)
      simp [ht1, ht2]
    ·
      have h1B2 : D₂.1.2.val ≤ (D₂.1.1 x₁).val := by have := (hcol x₁).not.mp h1R; omega
      have h2R2 : (D₂.1.1 x₂).val < D₂.1.2.val := (hcol x₂).mp h2R
      have hf1 : ¬ (D₁.1.1 x₁ < D₁.1.1 x₂) := by rw [Fin.lt_def]; omega
      have hf2 : ¬ (D₂.1.1 x₁ < D₂.1.1 x₂) := by rw [Fin.lt_def]; omega
      simp [hf1, hf2]
    ·
      have h1B1 : D₁.1.2.val ≤ (D₁.1.1 x₁).val := by omega
      have h2B1 : D₁.1.2.val ≤ (D₁.1.1 x₂).val := by omega
      have h1B2 : D₂.1.2.val ≤ (D₂.1.1 x₁).val := by have := (hcol x₁).not.mp h1R; omega
      have h2B2 : D₂.1.2.val ≤ (D₂.1.1 x₂).val := by have := (hcol x₂).not.mp h2R; omega
      by_cases hx₁S : x₁ ∈ S
      · have h1iso1 : isIsoBlue D₁ x₁ := by
          have hm := hS₁ hx₁S; simp only [isoSet, Finset.mem_union, isoRedSet, isoBlueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact hm.resolve_left (fun hr => by have := hr.1; omega)
        have h1iso2 : isIsoBlue D₂ x₁ := by
          have hm := hS₂ hx₁S; simp only [isoSet, Finset.mem_union, isoRedSet, isoBlueSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact hm.resolve_left (fun hr => by have := hr.1; omega)
        have hf1 : ¬ (D₁.1.1 x₁ < D₁.1.1 x₂) := not_lt.mpr (le_of_lt (isoBlue_rtlMax h1iso1 h2B1 hx₁₂))
        have hf2 : ¬ (D₂.1.1 x₁ < D₂.1.1 x₂) := not_lt.mpr (le_of_lt (isoBlue_rtlMax h1iso2 h2B2 hx₁₂))
        simp [hf1, hf2]
      · by_cases hx₂S : x₂ ∈ S
        · rw [isoBlue_lt_iff_nonDel hS₁ (n - 1 - x₂.val) x₂ rfl hx₂S h2B1 x₁ hx₁₂ hx₁S h1B1,
              isoBlue_lt_iff_nonDel hS₂ (n - 1 - x₂.val) x₂ rfl hx₂S h2B2 x₁ hx₁₂ hx₁S h1B2]
          constructor <;> rintro ⟨z, hx₂z, hznS, hzB, hzy⟩
          · exact ⟨z, hx₂z, hznS, by have := (hcol z).not.mp (by omega); omega, (hnonDel_lt x₁ z hx₁S hznS).mp hzy⟩
          · exact ⟨z, hx₂z, hznS, by have := (hcol z).not.mpr (by omega); omega, (hnonDel_lt x₁ z hx₁S hznS).mpr hzy⟩
        · exact hnonDel_lt x₁ x₂ hx₁S hx₂S
  have hp_eq : D₁.1.1 = D₂.1.1 := by
    apply perm_eq_of_lt_iff
    intro x y
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hlt_ordered x y hxy
    · simp
    · constructor <;> intro h
      · by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · exact ne_of_lt hyx (D₂.1.1.injective heq)
        · exact lt_asymm h ((hlt_ordered y x hyx).mpr hgt)
      · by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · exact ne_of_lt hyx (D₁.1.1.injective heq)
        · exact lt_asymm h ((hlt_ordered y x hyx).mp hgt)
  exact Subtype.ext (Prod.ext hp_eq hk_eq)


theorem domino_formula_le_27_4 (m : ℕ) :
    ((2 * (3 * m + 3).factorial / ((m + 2).factorial * (2 * m + 3).factorial) : ℕ) : ℝ) ≤
      ((27 : ℝ) / 4) ^ m := by
  have hden_pos : (0 : ℝ) < (((m + 2).factorial * (2 * m + 3).factorial : ℕ) : ℝ) := by positivity
  have hmul_le : ((2 * (3 * m + 3).factorial / ((m + 2).factorial * (2 * m + 3).factorial) : ℕ) : ℝ) *
      (((m + 2).factorial * (2 * m + 3).factorial : ℕ) : ℝ) ≤ ((2 * (3 * m + 3).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (2 * (3 * m + 3).factorial) ((m + 2).factorial * (2 * m + 3).factorial)
  suffices hmain : ((2 * (3 * m + 3).factorial : ℕ) : ℝ) ≤
      ((27 : ℝ) / 4) ^ m * (((m + 2).factorial * (2 * m + 3).factorial : ℕ) : ℝ) by
    exact le_of_mul_le_mul_right (le_trans hmul_le hmain) hden_pos
  clear hmul_le hden_pos
  induction m with
  | zero => norm_num [Nat.factorial]
  | succ m ih =>
    have hf1 : (3 * (m + 1) + 3).factorial = (3 * m + 6) * (3 * m + 5) * (3 * m + 4) * (3 * m + 3).factorial := by
      have h1 : 3 * (m + 1) + 3 = (3 * m + 5) + 1 := by omega
      have h2 : 3 * m + 5 = (3 * m + 4) + 1 := by omega
      have h3 : 3 * m + 4 = (3 * m + 3) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, h3, Nat.factorial_succ]; ring
    have hf2 : (m + 1 + 2).factorial = (m + 3) * (m + 2).factorial := by
      have : m + 1 + 2 = (m + 2) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hf3 : (2 * (m + 1) + 3).factorial = (2 * m + 5) * (2 * m + 4) * (2 * m + 3).factorial := by
      have h1 : 2 * (m + 1) + 3 = (2 * m + 4) + 1 := by omega
      have h2 : 2 * m + 4 = (2 * m + 3) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]; ring
    rw [hf1, hf2, hf3, pow_succ]
    push_cast at ih ⊢
    have hpoly : ((3 * (m : ℝ) + 6) * (3 * (m : ℝ) + 5) * (3 * (m : ℝ) + 4)) ≤
        ((27 : ℝ) / 4) * ((m : ℝ) + 3) * (2 * (m : ℝ) + 5) * (2 * (m : ℝ) + 4) := by
      nlinarith
    calc (2 : ℝ) * ((3 * (m : ℝ) + 6) * (3 * (m : ℝ) + 5) * (3 * (m : ℝ) + 4) * ((3 * m + 3).factorial : ℝ))
        = ((3 * (m : ℝ) + 6) * (3 * (m : ℝ) + 5) * (3 * (m : ℝ) + 4)) * (2 * ((3 * m + 3).factorial : ℝ)) := by ring
      _ ≤ (((27 : ℝ) / 4) * ((m : ℝ) + 3) * (2 * (m : ℝ) + 5) * (2 * (m : ℝ) + 4)) *
            (((27 : ℝ) / 4) ^ m * (((m + 2).factorial : ℝ) * ((2 * m + 3).factorial : ℝ))) :=
          mul_le_mul hpoly ih (by positivity) (by positivity)
      _ = ((27 : ℝ) / 4) ^ m * ((27 : ℝ) / 4) *
            ((((m : ℝ) + 3) * ((m + 2).factorial : ℝ)) * ((2 * (m : ℝ) + 5) * (2 * (m : ℝ) + 4) * ((2 * m + 3).factorial : ℝ))) := by ring

theorem sum_domino_alpha_iso_le
    (hBBEPP : ∀ m : ℕ, Fintype.card (Domino m) =
      2 * (3 * m + 3).factorial / ((m + 2).factorial * (2 * m + 3).factorial)) (n : ℕ) :
    ∑ D : Domino n, ((ALPHA_NUM : ℝ) / (ALPHA_DEN : ℝ)) ^ (isoSet D).card ≤
      ((709 : ℝ) / 100) ^ n := by
  classical
  have hpow_sum : ∀ (s : Finset (Fin n)),
      ((17 : ℝ) / 100 + 1) ^ s.card = ∑ S ∈ s.powerset, ((17 : ℝ) / 100) ^ S.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, pow_succ, ih, Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · have hterm : ∑ x ∈ s.powerset, ((17 : ℝ) / 100) ^ (insert a x).card =
              ((17 : ℝ) / 100) * ∑ x ∈ s.powerset, ((17 : ℝ) / 100) ^ x.card := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x hx
            have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
            rw [Finset.card_insert_of_notMem hax, pow_succ, mul_comm]
          rw [hterm]; ring
        · intro x₁ hx₁ x₂ hx₂ heq
          have ha₁ : a ∉ x₁ := fun h => ha (Finset.mem_powerset.mp hx₁ h)
          have ha₂ : a ∉ x₂ := fun h => ha (Finset.mem_powerset.mp hx₂ h)
          have := congrArg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · rw [Finset.disjoint_left]; intro t ht hmem
        rcases Finset.mem_image.mp hmem with ⟨u, _, rfl⟩
        exact ha (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))
  have hexp : ∀ D : Domino n,
      ((ALPHA_NUM : ℝ) / (ALPHA_DEN : ℝ)) ^ (isoSet D).card =
        ∑ S ∈ (isoSet D).powerset, ((17 : ℝ) / 100) ^ S.card := by
    intro D
    have h1 : ((ALPHA_NUM : ℝ) / (ALPHA_DEN : ℝ)) = (17 : ℝ) / 100 + 1 := by
      unfold ALPHA_NUM ALPHA_DEN; norm_num
    rw [h1]; exact hpow_sum (isoSet D)
  simp_rw [hexp]
  let Pairs (m : ℕ) : Finset (Domino n × Finset (Fin n)) :=
    Finset.univ.filter (fun p => p.2 ⊆ isoSet p.1 ∧ (Finset.univ \ p.2).card = m)
  have hgroup : ∑ D : Domino n, ∑ S ∈ (isoSet D).powerset, ((17 : ℝ) / 100) ^ S.card =
      ∑ m ∈ Finset.range (n + 1), ((17 : ℝ) / 100) ^ (n - m) * ((Pairs m).card : ℝ) := by
    have hsig : ∑ D : Domino n, ∑ S ∈ (isoSet D).powerset, ((17 : ℝ) / 100) ^ S.card =
        ∑ x ∈ (Finset.univ : Finset (Domino n)).sigma (fun D => (isoSet D).powerset),
          ((17 : ℝ) / 100) ^ x.2.card :=
      (Finset.sum_sigma (Finset.univ : Finset (Domino n)) (fun D => (isoSet D).powerset)
        (fun x => ((17 : ℝ) / 100) ^ x.2.card)).symm
    rw [hsig]
    have hbij : ∑ x ∈ (Finset.univ : Finset (Domino n)).sigma (fun D => (isoSet D).powerset),
        ((17 : ℝ) / 100) ^ x.2.card =
        ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Pairs m, ((17 : ℝ) / 100) ^ p.2.card := by
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_bij (fun x _ => (x.1, x.2))
        · intro x hx
          rcases Finset.mem_sigma.mp hx with ⟨_, hS⟩
          rw [Finset.mem_biUnion]
          refine ⟨(Finset.univ \ x.2).card, Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ x.2))),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hS, rfl⟩⟩
        · intro x₁ _ x₂ _ h
          exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
        · intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨m, _, hm⟩
          rcases Finset.mem_filter.mp hm with ⟨_, hsub, _⟩
          exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr hsub⟩, rfl⟩
        · intro _ _; rfl
      · intro m₁ _ m₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [hbij]
    apply Finset.sum_congr rfl; intro m hm
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hconst : ∑ p ∈ Pairs m, ((17 : ℝ) / 100) ^ p.2.card =
        ∑ _p ∈ Pairs m, ((17 : ℝ) / 100) ^ (n - m) := by
      apply Finset.sum_congr rfl; intro p hp
      have hcs : (Finset.univ \ p.2).card = m := (Finset.mem_filter.mp hp).2.2
      have hsc : p.2.card = n - m := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hcs
        have := Finset.card_le_univ p.2; rw [Fintype.card_fin] at this; omega
      rw [hsc]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hgroup]
  have hcard_pairs : ∀ m ∈ Finset.range (n + 1),
      (Pairs m).card ≤ n.choose m * 2 ^ (n - m) * Fintype.card (Domino m) := by
    intro m hm
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    let Target := (Finset.univ : Finset (Domino m)) ×ˢ
      ((Finset.powersetCard (n - m) (Finset.univ : Finset (Fin n))).sigma (fun S => S.powerset))
    have hcard_T : Target.card = n.choose m * 2 ^ (n - m) * Fintype.card (Domino m) := by
      rw [Finset.card_product, Finset.card_univ, Finset.card_sigma]
      have hsum2 : ∑ S ∈ Finset.powersetCard (n - m) (Finset.univ : Finset (Fin n)), S.powerset.card =
          n.choose (n - m) * 2 ^ (n - m) := by
        have hcongr : ∑ S ∈ Finset.powersetCard (n - m) (Finset.univ : Finset (Fin n)), S.powerset.card =
            ∑ _S ∈ Finset.powersetCard (n - m) (Finset.univ : Finset (Fin n)), 2 ^ (n - m) := by
          apply Finset.sum_congr rfl; intro S hS
          rw [Finset.card_powerset, (Finset.mem_powersetCard.mp hS).2]
        rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hsum2, Nat.choose_symm hmn]; ring
    rw [← hcard_T]
    rcases (Pairs m).eq_empty_or_nonempty with hemp | ⟨p0, hp0⟩
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hp0m : (Finset.univ \ p0.2).card = m := (Finset.mem_filter.mp hp0).2.2
      apply Finset.card_le_card_of_injOn (fun p =>
        if h : (Finset.univ \ p.2).card = m then
          (deleteSubset p.1 p.2 h, ⟨p.2, p.2.filter (fun x => (p.1.1.1 x).val < p.1.1.2.val)⟩)
        else
          (deleteSubset p0.1 p0.2 hp0m, ⟨∅, ∅⟩))
      · intro p hp
        simp only [Finset.mem_coe, Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨_, hcm⟩
        simp only [hcm, ↓reduceDIte, Finset.mem_coe, Target, Finset.mem_product, Finset.mem_univ,
                   true_and, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset]
        have hsc : p.2.card = n - m := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hcm
          have := Finset.card_le_univ p.2; rw [Fintype.card_fin] at this; omega
        exact ⟨⟨Finset.subset_univ _, hsc⟩, Finset.filter_subset _ _⟩
      · intro ⟨D₁, S₁⟩ hp₁ ⟨D₂, S₂⟩ hp₂ heq
        simp only [Finset.mem_coe, Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        rcases hp₁ with ⟨hS₁, hcm₁⟩
        rcases hp₂ with ⟨hS₂, hcm₂⟩
        simp only [hcm₁, hcm₂, ↓reduceDIte, Prod.mk.injEq] at heq
        rcases heq with ⟨hD', hSig⟩
        have hSeq : S₁ = S₂ := congrArg Sigma.fst hSig
        have hRedS : S₁.filter (fun x => (D₁.1.1 x).val < D₁.1.2.val) =
            S₂.filter (fun x => (D₂.1.1 x).val < D₂.1.2.val) := by
          have := eq_of_heq (Sigma.ext_iff.mp hSig).2; exact this
        subst hSeq
        exact Prod.ext (deleteSubset_injective hcm₁ hS₁ hS₂ hD' hRedS) rfl
  calc ∑ m ∈ Finset.range (n + 1), ((17 : ℝ) / 100) ^ (n - m) * ((Pairs m).card : ℝ)
      ≤ ∑ m ∈ Finset.range (n + 1),
          ((27 : ℝ) / 4) ^ m * ((34 : ℝ) / 100) ^ (n - m) * (n.choose m : ℝ) := by
        apply Finset.sum_le_sum; intro m hm
        have hc : ((Pairs m).card : ℝ) ≤ (n.choose m : ℝ) * (2 : ℝ) ^ (n - m) * (Fintype.card (Domino m) : ℝ) := by
          exact_mod_cast hcard_pairs m hm
        have hd : (Fintype.card (Domino m) : ℝ) ≤ ((27 : ℝ) / 4) ^ m := by
          rw [hBBEPP m]; exact domino_formula_le_27_4 m
        have hstep : ((Pairs m).card : ℝ) ≤ (n.choose m : ℝ) * (2 : ℝ) ^ (n - m) * ((27 : ℝ) / 4) ^ m :=
          le_trans hc (mul_le_mul_of_nonneg_left hd (by positivity))
        have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ ((17 : ℝ) / 100) ^ (n - m))
        have hrhs : ((17 : ℝ) / 100) ^ (n - m) * ((n.choose m : ℝ) * (2 : ℝ) ^ (n - m) * ((27 : ℝ) / 4) ^ m) =
            ((27 : ℝ) / 4) ^ m * ((34 : ℝ) / 100) ^ (n - m) * (n.choose m : ℝ) := by
          have h34 : ((34 : ℝ) / 100) ^ (n - m) = ((17 : ℝ) / 100) ^ (n - m) * (2 : ℝ) ^ (n - m) := by
            rw [← mul_pow]; norm_num
          rw [h34]; ring
        linarith
    _ = ((27 : ℝ) / 4 + (34 : ℝ) / 100) ^ n := (add_pow ((27 : ℝ) / 4) ((34 : ℝ) / 100) n).symm
    _ = ((709 : ℝ) / 100) ^ n := by norm_num

end Av1324C30aUB
