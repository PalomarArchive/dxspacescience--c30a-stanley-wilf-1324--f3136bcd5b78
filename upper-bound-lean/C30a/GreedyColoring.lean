module

public import C30a.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import C30a.Raney

@[expose] public section

namespace Av1324C30aUB


def greedyRedAux {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ → Finset (Fin n)
  | 0 => ∅
  | v + 1 =>
    let prev := greedyRedAux σ v
    if hv : v < n then
      let x := σ.symm ⟨v, hv⟩
      if ∃ a ∈ prev, ∃ c ∈ prev, a < x ∧ x < c ∧ σ a < σ c then
        prev
      else
        insert x prev
    else
      prev

def greedyRed {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  greedyRedAux σ n

theorem greedyRedAux_sub_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ (v : ℕ) {i : Fin n}, i ∈ greedyRedAux σ v → (σ i).val < v
  | 0, _, hi => by simp [greedyRedAux] at hi
  | v + 1, i, hi => by
    unfold greedyRedAux at hi
    dsimp only at hi
    split_ifs at hi with hv hbad
    · exact Nat.lt_succ_of_lt (greedyRedAux_sub_lt σ v hi)
    · rcases Finset.mem_insert.mp hi with rfl | hprev
      · simp
      · exact Nat.lt_succ_of_lt (greedyRedAux_sub_lt σ v hprev)
    · exact Nat.lt_succ_of_lt (greedyRedAux_sub_lt σ v hi)

theorem greedyRedAux_mono {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ {v w : ℕ}, v ≤ w → greedyRedAux σ v ⊆ greedyRedAux σ w := by
  intro v w hvw
  induction hvw with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    intro i hi
    have hm := ih hi
    unfold greedyRedAux
    dsimp only
    split_ifs
    · exact hm
    · exact Finset.mem_insert_of_mem hm
    · exact hm

theorem greedyRedAux_iff_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ (v : ℕ), v ≤ n → ∀ {i : Fin n}, (σ i).val < v →
      (i ∈ greedyRedAux σ v ↔ i ∈ greedyRed σ) := by
  intro v hv i hlt
  constructor
  · intro hi
    exact greedyRedAux_mono σ hv hi
  · intro hi
    have hdown : ∀ w, v ≤ w → i ∈ greedyRedAux σ w → i ∈ greedyRedAux σ v := by
      intro w hvw
      induction hvw with
      | refl => exact id
      | @step m hvm ih =>
        intro him
        unfold greedyRedAux at him
        dsimp only at him
        split_ifs at him with hm hbad
        · exact ih him
        · rcases Finset.mem_insert.mp him with hi_eq | hprev
          · rw [hi_eq, Equiv.apply_symm_apply] at hlt
            dsimp only at hlt
            have hvm' : v ≤ m := hvm
            omega
          · exact ih hprev
        · exact ih him
    exact hdown n hv hi

theorem not_mem_greedyRed_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∉ greedyRed σ ↔
      ∃ a ∈ greedyRed σ, ∃ c ∈ greedyRed σ, a < i ∧ i < c ∧ σ a < σ c ∧ σ c < σ i := by
  set v := (σ i).val
  have hv : v < n := (σ i).isLt
  have hx : σ.symm ⟨v, hv⟩ = i := by
    apply σ.injective; simp [v]
  have hiff : i ∈ greedyRed σ ↔ i ∈ greedyRedAux σ (v + 1) :=
    (greedyRedAux_iff_lt σ (v + 1) (by omega) (by omega)).symm
  rw [hiff]
  unfold greedyRedAux
  dsimp only
  simp only [hv, ↓reduceDIte, hx]
  by_cases hbad : ∃ a ∈ greedyRedAux σ v, ∃ c ∈ greedyRedAux σ v, a < i ∧ i < c ∧ σ a < σ c
  · simp only [hbad, ↓reduceIte]
    have hnot : i ∉ greedyRedAux σ v := fun h => by
      have := greedyRedAux_sub_lt σ v h; omega
    simp only [hnot, not_false_eq_true, true_iff]
    rcases hbad with ⟨a, ha, c, hc, hai, hic, hac⟩
    have ha_lt := greedyRedAux_sub_lt σ v ha
    have hc_lt := greedyRedAux_sub_lt σ v hc
    exact ⟨a, (greedyRedAux_iff_lt σ v (by omega) ha_lt).mp ha,
           c, (greedyRedAux_iff_lt σ v (by omega) hc_lt).mp hc,
           hai, hic, hac, hc_lt⟩
  · simp only [hbad, ↓reduceIte]
    simp only [Finset.mem_insert_self, not_true_eq_false, false_iff]
    rintro ⟨a, ha, c, hc, hai, hic, hac, hci⟩
    have ha_lt : (σ a).val < v := lt_trans hac hci
    have hc_lt : (σ c).val < v := hci
    exact hbad ⟨a, (greedyRedAux_iff_lt σ v (by omega) ha_lt).mpr ha,
                c, (greedyRedAux_iff_lt σ v (by omega) hc_lt).mpr hc, hai, hic, hac⟩

theorem greedyRed_avoids132 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Avoids132 σ (fun i => i ∈ greedyRed σ) := by
  intro a b c hab hbc ha hb hc ⟨hac, hcb⟩
  exact (not_mem_greedyRed_iff σ b).mpr ⟨a, ha, c, hc, hab, hbc, hac, hcb⟩ hb

theorem no_red_NE_blue {n : ℕ} {σ : Equiv.Perm (Fin n)} (h1324 : Avoids1324 σ)
    {b r : Fin n} (hb : b ∉ greedyRed σ) (hr : r ∈ greedyRed σ) (hbr : b < r) :
    σ r < σ b := by
  by_contra hge
  have hlt : σ b < σ r := lt_of_le_of_ne (not_lt.mp hge) (fun heq => by
    have := σ.injective heq; exact ne_of_lt hbr this)
  rcases (not_mem_greedyRed_iff σ b).mp hb with ⟨a, ha, c, hc, hab, hbc, hac, hcb⟩
  rcases lt_trichotomy c r with hcr | rfl | hrc
  · exact h1324 a b c r hab hbc hcr ⟨hac, hcb, hlt⟩
  · exact not_lt.mpr (le_of_lt hcb) hlt
  · exact greedyRed_avoids132 σ a r c (lt_trans hab hbr) hrc ha hr hc ⟨hac, lt_trans hcb hlt⟩

theorem greedyBlue_avoids213 {n : ℕ} {σ : Equiv.Perm (Fin n)} (h1324 : Avoids1324 σ) :
    Avoids213 σ (fun i => i ∉ greedyRed σ) := by
  intro x y z hxy hyz hx hy hz ⟨hyx, hxz⟩
  rcases (not_mem_greedyRed_iff σ x).mp hx with ⟨a', ha', c', hc', ha'x, hxc', ha'c', hc'x⟩
  rcases lt_trichotomy c' z with hc'z | rfl | hzc'
  · exact h1324 a' x c' z ha'x hxc' hc'z ⟨ha'c', hc'x, hxz⟩
  · exact hz hc'
  · have hc'y : σ c' < σ y := no_red_NE_blue h1324 hy hc' (lt_trans hyz hzc')
    exact h1324 a' x y z ha'x hxy hyz ⟨lt_trans ha'c' hc'y, hyx, hxz⟩


noncomputable def rankIn {n : ℕ} (s : Finset (Fin n)) (x : Fin n) : ℕ :=
  (s.filter (fun y => y < x)).card

theorem rankIn_lt {n : ℕ} {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) :
    rankIn s x < s.card := by
  unfold rankIn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ s)]
  exact ⟨x, hx, by simp⟩

theorem rankIn_strictMono {n : ℕ} {s : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ s) (_hy : y ∈ s) (hxy : x < y) :
    rankIn s x < rankIn s y := by
  unfold rankIn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, by simp⟩
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 hxy⟩

theorem rankIn_lt_iff {n : ℕ} {s : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ s) (hy : y ∈ s) :
    rankIn s x < rankIn s y ↔ x < y := by
  constructor
  · intro h
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hyx
    · exact lt_irrefl _ h
    · exact lt_asymm h (rankIn_strictMono hy hx hyx)
  · exact rankIn_strictMono hx hy

noncomputable def shiftPermFun {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n)) (i : Fin n) : Fin n :=
  let redY : Finset (Fin n) := R.image σ
  let blueY : Finset (Fin n) := (Finset.univ \ R).image σ
  if hi : i ∈ R then
    ⟨rankIn redY (σ i),
     lt_of_lt_of_le (rankIn_lt (Finset.mem_image_of_mem σ hi))
       (by rw [Finset.card_image_of_injective _ σ.injective]; simpa using Finset.card_le_univ R)⟩
  else
    have hbi : i ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    have hlt : rankIn blueY (σ i) < (Finset.univ \ R).card := by
      simpa [blueY, Finset.card_image_of_injective _ σ.injective] using
        rankIn_lt (Finset.mem_image_of_mem σ hbi)
    have hsum : R.card + (Finset.univ \ R).card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ R
      rw [Fintype.card_fin] at this; omega
    ⟨R.card + rankIn blueY (σ i), by omega⟩

theorem shiftPermFun_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n)) :
    Function.Injective (shiftPermFun σ R) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  unfold shiftPermFun at hv
  have hrcard : (R.image σ).card = R.card := Finset.card_image_of_injective _ σ.injective
  by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
  · simp only [hi, hj, ↓reduceDIte] at hv
    have hi' := Finset.mem_image_of_mem σ hi
    have hj' := Finset.mem_image_of_mem σ hj
    apply σ.injective
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (rankIn_strictMono hi' hj' hlt) hv
    · exact ne_of_gt (rankIn_strictMono hj' hi' hgt) hv
  · simp only [hi, hj, ↓reduceDIte] at hv
    have hlt := rankIn_lt (Finset.mem_image_of_mem σ hi)
    rw [hrcard] at hlt; omega
  · simp only [hi, hj, ↓reduceDIte] at hv
    have hlt := rankIn_lt (Finset.mem_image_of_mem σ hj)
    rw [hrcard] at hlt; omega
  · simp only [hi, hj, ↓reduceDIte] at hv
    have hbi : i ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    have hbj : j ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    have hi' := Finset.mem_image_of_mem σ hbi
    have hj' := Finset.mem_image_of_mem σ hbj
    have hreq : rankIn ((Finset.univ \ R).image σ) (σ i) = rankIn ((Finset.univ \ R).image σ) (σ j) := by omega
    apply σ.injective
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (rankIn_strictMono hi' hj' hlt) hreq
    · exact ne_of_gt (rankIn_strictMono hj' hi' hgt) hreq

noncomputable def shiftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (shiftPermFun σ R)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨shiftPermFun_injective σ R, rfl⟩)

theorem shiftPerm_lt_card_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n)) (i : Fin n) :
    (shiftPerm σ R i).val < R.card ↔ i ∈ R := by
  change (shiftPermFun σ R i).val < R.card ↔ i ∈ R
  unfold shiftPermFun
  by_cases hi : i ∈ R
  · simp only [hi, ↓reduceDIte, iff_true]
    have := rankIn_lt (Finset.mem_image_of_mem σ hi)
    rwa [Finset.card_image_of_injective _ σ.injective] at this
  · simp only [hi, ↓reduceDIte, iff_false]; omega

theorem shiftPerm_lt_iff_of_red {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ R) (hj : j ∈ R) :
    shiftPerm σ R i < shiftPerm σ R j ↔ σ i < σ j := by
  change (shiftPermFun σ R i).val < (shiftPermFun σ R j).val ↔ σ i < σ j
  unfold shiftPermFun
  simp only [hi, hj, ↓reduceDIte]
  exact rankIn_lt_iff (Finset.mem_image_of_mem σ hi) (Finset.mem_image_of_mem σ hj)

theorem shiftPerm_lt_iff_of_blue {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Finset (Fin n))
    {i j : Fin n} (hi : i ∉ R) (hj : j ∉ R) :
    shiftPerm σ R i < shiftPerm σ R j ↔ σ i < σ j := by
  change (shiftPermFun σ R i).val < (shiftPermFun σ R j).val ↔ σ i < σ j
  unfold shiftPermFun
  simp only [hi, hj, ↓reduceDIte]
  have hbi : i ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
  have hbj : j ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  have hiff := rankIn_lt_iff (Finset.mem_image_of_mem σ hbi) (Finset.mem_image_of_mem σ hbj)
  omega

noncomputable def dominoOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (h1324 : Avoids1324 σ) : Domino n := by
  let R := greedyRed σ
  let p := shiftPerm σ R
  let k : Fin (n + 1) := ⟨R.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ R)⟩
  have hred_iff : ∀ i, (p i).val < k.val ↔ i ∈ R := shiftPerm_lt_card_iff σ R
  have hblue_iff : ∀ i, k.val ≤ (p i).val ↔ i ∉ R := fun i => by
    rw [← hred_iff i]; omega
  have h132 : Avoids132 p (fun i => (p i).val < k.val) := by
    intro a b c hab hbc ha hb hc ⟨hac, hcb⟩
    rw [hred_iff] at ha hb hc
    rw [shiftPerm_lt_iff_of_red σ R ha hc] at hac
    rw [shiftPerm_lt_iff_of_red σ R hc hb] at hcb
    exact greedyRed_avoids132 σ a b c hab hbc ha hb hc ⟨hac, hcb⟩
  have h213 : Avoids213 p (fun i => k.val ≤ (p i).val) := by
    intro a b c hab hbc ha hb hc ⟨hba, hac⟩
    rw [hblue_iff] at ha hb hc
    rw [shiftPerm_lt_iff_of_blue σ R hb ha] at hba
    rw [shiftPerm_lt_iff_of_blue σ R ha hc] at hac
    exact greedyBlue_avoids213 h1324 a b c hab hbc ha hb hc ⟨hba, hac⟩
  have hp1324 : Avoids1324 p := by
    intro i j l m hij hjl hlm ⟨hil, hlj, hjm⟩
    by_cases hjR : j ∈ R
    ·
      have hjlt : (p j).val < k.val := (hred_iff j).mpr hjR
      have hilt : (p i).val < k.val := lt_trans (lt_trans hil hlj) hjlt
      have hllt : (p l).val < k.val := lt_trans hlj hjlt
      exact h132 i j l hij hjl hilt hjlt hllt ⟨hil, hlj⟩
    · by_cases hlR : l ∈ R
      ·
        have hilt : (p i).val < k.val := lt_trans hil ((hred_iff l).mpr hlR)
        have hiR : i ∈ R := (hred_iff i).mp hilt
        have hmge : k.val ≤ (p m).val := le_of_lt (lt_of_le_of_lt ((hblue_iff j).mpr hjR) hjm)
        have hmB : m ∉ R := (hblue_iff m).mp hmge
        have h1 : σ i < σ l := (shiftPerm_lt_iff_of_red σ R hiR hlR).mp hil
        have h2 : σ l < σ j := no_red_NE_blue h1324 hjR hlR hjl
        have h3 : σ j < σ m := (shiftPerm_lt_iff_of_blue σ R hjR hmB).mp hjm
        exact h1324 i j l m hij hjl hlm ⟨h1, h2, h3⟩
      ·
        have hlge : k.val ≤ (p l).val := (hblue_iff l).mpr hlR
        have hjge : k.val ≤ (p j).val := (hblue_iff j).mpr hjR
        have hmge : k.val ≤ (p m).val := le_of_lt (lt_of_le_of_lt hjge hjm)
        exact h213 j l m hjl hlm hjge hlge hmge ⟨hlj, hjm⟩
  exact ⟨(p, k), hp1324, h132, h213⟩

theorem dominoOf_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (h1324 : Avoids1324 σ) :
    (dominoOf σ h1324).1.1 = shiftPerm σ (greedyRed σ) := rfl

theorem dominoOf_k {n : ℕ} (σ : Equiv.Perm (Fin n)) (h1324 : Avoids1324 σ) :
    (dominoOf σ h1324).1.2.val = (greedyRed σ).card := rfl


def redWord {n : ℕ} (D : Domino n) : List Bool :=
  let p := D.1.1
  let k := D.1.2.val
  (List.range k).map (fun r =>
    if hr : r < n then
      decide (∃ v : Fin n, v.val < r ∧ p.symm v < p.symm ⟨r, hr⟩)
    else false)

def blueWord {n : ℕ} (D : Domino n) : List Bool :=
  let p := D.1.1
  let k := D.1.2.val
  (List.range (n - k)).map (fun b =>
    if hb : k + b < n then
      !decide (∃ v : Fin n, k + b < v.val ∧ p.symm ⟨k + b, hb⟩ < p.symm v)
    else true)

def isNoCBInterleaving : Bool → List Bool → List Bool → List Bool → Bool
  | _, [], [], [] => true
  | lastC, u0 :: us, vs, false :: bs =>
    !(lastC && u0) && isNoCBInterleaving false us vs bs
  | _, us, v0 :: vs, true :: bs =>
    isNoCBInterleaving (!v0) us vs bs
  | _, _, _, _ => false

theorem card_noCBInterleaving_le (lastC : Bool) :
    ∀ (u v : List Bool),
      ((Finset.univ : Finset (Fin (u.length + v.length) → Bool)).filter (fun f =>
        isNoCBInterleaving lastC u v (List.ofFn f) = true)).card ≤ noCBCount lastC u v := by
  intro u
  induction u generalizing lastC with
  | nil =>
    intro v
    have hnc : noCBCount lastC [] v = 1 := by cases v <;> simp [noCBCount]
    rw [hnc]
    have huniq : ∀ (lc : Bool) (w bs : List Bool),
        bs.length = w.length →
        isNoCBInterleaving lc [] w bs = true → ∀ b ∈ bs, b = true := by
      intro lc w; revert lc
      induction w with
      | nil =>
        intro lc bs hlen _ b hb
        cases bs with
        | nil => simp at hb
        | cons _ _ => simp at hlen
      | cons v0 vs ih =>
        intro lc bs hlen hok b hb
        cases bs with
        | nil => simp at hlen
        | cons hd tl =>
          cases hd
          · simp [isNoCBInterleaving] at hok
          · simp only [List.mem_cons] at hb
            rcases hb with rfl | htl
            · rfl
            · exact ih (!v0) tl (by simpa using hlen) hok b htl
    have hsub : (Finset.univ : Finset (Fin (([] : List Bool).length + v.length) → Bool)).filter (fun f =>
        isNoCBInterleaving lastC [] v (List.ofFn f) = true) ⊆ {fun _ => true} := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [Finset.mem_singleton]
      funext i
      exact huniq lastC v (List.ofFn f) (by simp) hf (f i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | cons u0 us ihu =>
    intro v
    induction v generalizing lastC with
    | nil =>
      simp only [List.length_nil, add_zero, noCBCount]
      have huniq : ∀ (lc : Bool) (w bs : List Bool),
          bs.length = w.length →
          isNoCBInterleaving lc w [] bs = true → ∀ b ∈ bs, b = false := by
        intro lc w; revert lc
        induction w with
        | nil =>
          intro lc bs hlen _ b hb
          cases bs with
          | nil => simp at hb
          | cons _ _ => simp at hlen
        | cons a as ih =>
          intro lc bs hlen hok b hb
          cases bs with
          | nil => simp at hlen
          | cons hd tl =>
            cases hd
            · simp only [isNoCBInterleaving, Bool.and_eq_true] at hok
              simp only [List.mem_cons] at hb
              rcases hb with rfl | htl
              · rfl
              · exact ih false tl (by simpa using hlen) hok.2 b htl
            · simp [isNoCBInterleaving] at hok
      have hsub : (Finset.univ : Finset (Fin (u0 :: us).length → Bool)).filter (fun f =>
          isNoCBInterleaving lastC (u0 :: us) [] (List.ofFn f) = true) ⊆ {fun _ => false} := by
        intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        simp only [Finset.mem_singleton]
        funext i
        exact huniq lastC (u0 :: us) (List.ofFn f) List.length_ofFn hf (f i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | cons v0 vs ihv =>
      set N := (u0 :: us).length + (v0 :: vs).length
      have hNpos : 0 < N := by simp [N]
      let z0 : Fin N := ⟨0, hNpos⟩
      let S := (Finset.univ : Finset (Fin N → Bool)).filter (fun f =>
        isNoCBInterleaving lastC (u0 :: us) (v0 :: vs) (List.ofFn f) = true)
      let S0 := S.filter (fun f => f z0 = false)
      let S1 := S.filter (fun f => f z0 = true)
      have hcard_split : S.card = S0.card + S1.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext f
          simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
          cases hf0 : f z0 <;> simp
        · rw [Finset.disjoint_left]; intro f h0 h1
          simp only [S0, S1, Finset.mem_filter] at h0 h1
          rw [h0.2] at h1; exact Bool.false_ne_true h1.2
      have hlist_cons : ∀ f : Fin N → Bool,
          List.ofFn f = f z0 :: List.ofFn (fun i : Fin (N - 1) => f ⟨i.val + 1, by omega⟩) := by
        intro f
        apply List.ext_getElem
        · simp only [z0, List.length_ofFn, List.length_cons]; omega
        · intro i hi1 hi2
          cases i with
          | zero => simp [z0]
          | succ j => simp
      have hS0_le : S0.card ≤ (if lastC && u0 then 0 else noCBCount false us (v0 :: vs)) := by
        by_cases hcb : lastC && u0
        · simp only [hcb, ↓reduceIte]
          have hemp : S0 = ∅ := by
            ext f; simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨hok, hf0⟩
            rw [hlist_cons f, hf0] at hok
            simp [isNoCBInterleaving, hcb] at hok
          rw [hemp, Finset.card_empty]
        · simp only [hcb]
          have hlen_u : N - 1 = us.length + (v0 :: vs).length := by simp [N]; omega
          let T0 := (Finset.univ : Finset (Fin (us.length + (v0 :: vs).length) → Bool)).filter (fun g =>
            isNoCBInterleaving false us (v0 :: vs) (List.ofFn g) = true)
          have hcard0 : S0.card ≤ T0.card := by
            apply Finset.card_le_card_of_injOn (fun f (i : Fin (us.length + (v0 :: vs).length)) =>
              f ⟨i.val + 1, by omega⟩)
            · intro f hf
              simp only [S0, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
              simp only [T0, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
              have h1 := hf.1
              rw [hlist_cons f, hf.2] at h1
              have hcb_f : (lastC && u0) = false := Bool.eq_false_iff.mpr hcb
              simp only [isNoCBInterleaving, hcb_f, Bool.not_false, Bool.true_and] at h1
              have hof : List.ofFn (fun i : Fin (us.length + (v0 :: vs).length) => f ⟨i.val + 1, by omega⟩) =
                  List.ofFn (fun i : Fin (N - 1) => f ⟨i.val + 1, by omega⟩) := by
                apply List.ext_getElem <;> simp [hlen_u]
              rwa [hof]
            · intro f₁ hf₁ f₂ hf₂ heq
              simp only [S0, Finset.mem_coe, Finset.mem_filter] at hf₁ hf₂
              funext i
              rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
              · have hi : i = z0 := Fin.ext hi0
                rw [hi, hf₁.2, hf₂.2]
              · have hiLt : i.val < N := i.isLt
                have hi_sub : i.val - 1 < us.length + (v0 :: vs).length := by omega
                have hfun := congrFun heq ⟨i.val - 1, hi_sub⟩
                dsimp only at hfun
                have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin N) = i := Fin.ext (Nat.sub_add_cancel hipos)
                rwa [hidx] at hfun
          exact le_trans hcard0 (ihu false (v0 :: vs))
      have hS1_le : S1.card ≤ noCBCount (!v0) (u0 :: us) vs := by
        have hlen_v : N - 1 = (u0 :: us).length + vs.length := by simp [N]
        let T1 := (Finset.univ : Finset (Fin ((u0 :: us).length + vs.length) → Bool)).filter (fun g =>
          isNoCBInterleaving (!v0) (u0 :: us) vs (List.ofFn g) = true)
        have hcard1 : S1.card ≤ T1.card := by
          apply Finset.card_le_card_of_injOn (fun f (i : Fin ((u0 :: us).length + vs.length)) =>
            f ⟨i.val + 1, by omega⟩)
          · intro f hf
            simp only [S1, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
            simp only [T1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := hf.1
            rw [hlist_cons f, hf.2] at h1
            simp only [isNoCBInterleaving] at h1
            have hof : List.ofFn (fun i : Fin ((u0 :: us).length + vs.length) => f ⟨i.val + 1, by omega⟩) =
                List.ofFn (fun i : Fin (N - 1) => f ⟨i.val + 1, by omega⟩) := by
              apply List.ext_getElem <;> simp [hlen_v]
            rwa [hof]
          · intro f₁ hf₁ f₂ hf₂ heq
            simp only [S1, Finset.mem_coe, Finset.mem_filter] at hf₁ hf₂
            funext i
            rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
            · have hi : i = z0 := Fin.ext hi0
              rw [hi, hf₁.2, hf₂.2]
            · have hiLt : i.val < N := i.isLt
              have hi_sub : i.val - 1 < (u0 :: us).length + vs.length := by omega
              have hfun := congrFun heq ⟨i.val - 1, hi_sub⟩
              dsimp only at hfun
              have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin N) = i := Fin.ext (Nat.sub_add_cancel hipos)
              rwa [hidx] at hfun
        exact le_trans hcard1 (ihv (!v0))
      rw [hcard_split, noCBCount]
      exact Nat.add_le_add hS0_le hS1_le

noncomputable def colorWordY {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Fin n) : Bool :=
  decide (σ.symm y ∉ greedyRed σ)

theorem redWord_length {n : ℕ} (D : Domino n) : (redWord D).length = D.1.2.val := by
  simp [redWord]

theorem blueWord_length {n : ℕ} (D : Domino n) : (blueWord D).length = n - D.1.2.val := by
  simp [blueWord]

theorem colorWordY_isNoCB {n : ℕ} (σ : Equiv.Perm (Fin n)) (h1324 : Avoids1324 σ) :
    let D := dominoOf σ h1324
    isNoCBInterleaving false (redWord D) (blueWord D) (List.ofFn (colorWordY σ)) = true := by
  intro D
  let R := greedyRed σ
  let p := shiftPerm σ R
  let k := R.card
  have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ R
  have hred_at : ∀ r (hr : r < k), (redWord D).getD r false = true →
      ∃ a : Fin n, a ∈ R ∧ a < p.symm ⟨r, by omega⟩ ∧ σ a < σ (p.symm ⟨r, by omega⟩) := by
    intro r hr hu
    have hrn : r < n := by omega
    have hget : (redWord D).getD r false =
        decide (∃ v : Fin n, v.val < r ∧ p.symm v < p.symm ⟨r, hrn⟩) := by
      unfold redWord
      dsimp only [D]
      rw [dominoOf_perm, dominoOf_k]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                 List.getElem?_range (show r < (greedyRed σ).card from hr),
                 Option.map_some, Option.getD_some, hrn, ↓reduceDIte, p, R]
    rw [hget, decide_eq_true_eq] at hu
    rcases hu with ⟨v, hvr, hvlt⟩
    have hv_in_R : p.symm v ∈ R := by
      rw [← shiftPerm_lt_card_iff σ R]; simp [p]; omega
    have hr_in_R : p.symm ⟨r, hrn⟩ ∈ R := by
      rw [← shiftPerm_lt_card_iff σ R]; simp [p]; exact hr
    have hplt : p (p.symm v) < p (p.symm ⟨r, hrn⟩) := by simp [Fin.lt_def]; exact hvr
    have hσlt : σ (p.symm v) < σ (p.symm ⟨r, hrn⟩) :=
      (shiftPerm_lt_iff_of_red σ R hv_in_R hr_in_R).mp hplt
    exact ⟨p.symm v, hv_in_R, hvlt, hσlt⟩
  have hblue_at : ∀ b (hb : b < n - k), (blueWord D).getD b true = false →
      ∃ d : Fin n, d ∉ R ∧ p.symm ⟨k + b, by omega⟩ < d ∧ σ (p.symm ⟨k + b, by omega⟩) < σ d := by
    intro b hb hv
    have hbn : k + b < n := by omega
    have hget : (blueWord D).getD b true =
        !decide (∃ v : Fin n, k + b < v.val ∧ p.symm ⟨k + b, hbn⟩ < p.symm v) := by
      unfold blueWord
      dsimp only [D]
      rw [dominoOf_perm, dominoOf_k]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                 List.getElem?_range (show b < n - (greedyRed σ).card from hb),
                 Option.map_some, Option.getD_some, hbn, ↓reduceDIte, p, R, k]
    rw [hget, Bool.not_eq_false', decide_eq_true_eq] at hv
    rcases hv with ⟨v, hbv, hblt⟩
    have hv_not_R : p.symm v ∉ R := by
      rw [← shiftPerm_lt_card_iff σ R]; simp only [p, Equiv.apply_symm_apply]; dsimp only [k] at hbv; omega
    have hb_not_R : p.symm ⟨k + b, hbn⟩ ∉ R := by
      rw [← shiftPerm_lt_card_iff σ R]; simp only [p, Equiv.apply_symm_apply]; dsimp only [k]; omega
    have hplt : p (p.symm ⟨k + b, hbn⟩) < p (p.symm v) := by simp [Fin.lt_def]; exact hbv
    have hσlt : σ (p.symm ⟨k + b, hbn⟩) < σ (p.symm v) :=
      (shiftPerm_lt_iff_of_blue σ R hb_not_R hv_not_R).mp hplt
    exact ⟨p.symm v, hv_not_R, hblt, hσlt⟩
  let rCnt (y : ℕ) : ℕ := (R.filter (fun i => (σ i).val < y)).card
  let bCnt (y : ℕ) : ℕ := ((Finset.univ \ R).filter (fun i => (σ i).val < y)).card
  have hrCnt_eq_rank : ∀ i ∈ R, rCnt (σ i).val = (p i).val := by
    intro i hi
    change (R.filter (fun j => (σ j).val < (σ i).val)).card = (shiftPermFun σ R i).val
    unfold shiftPermFun
    simp only [hi, ↓reduceDIte, rankIn]
    apply Finset.card_bij (fun (j : Fin n) _ => σ j)
    · intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_image_of_mem σ hj.1, hj.2⟩
    · intro j₁ _ j₂ _ h; exact σ.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_image] at hy
      rcases hy.1 with ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hy.2⟩, rfl⟩
  have hbCnt_eq_rank : ∀ i ∉ R, bCnt (σ i).val = (p i).val - k := by
    intro i hi
    change ((Finset.univ \ R).filter (fun j => (σ j).val < (σ i).val)).card = (shiftPermFun σ R i).val - k
    unfold shiftPermFun
    simp only [hi, ↓reduceDIte, k, Nat.add_sub_cancel_left, rankIn]
    apply Finset.card_bij (fun (j : Fin n) _ => σ j)
    · intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_image_of_mem σ hj.1, hj.2⟩
    · intro j₁ _ j₂ _ h; exact σ.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_image] at hy
      rcases hy.1 with ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hy.2⟩, rfl⟩
  have hrCnt_step : ∀ y (hy : y < n),
      rCnt (y + 1) = rCnt y + (if σ.symm ⟨y, hy⟩ ∈ R then 1 else 0) := by
    intro y hy
    split_ifs with hmem
    · have hset : R.filter (fun i => (σ i).val < y + 1) =
          insert (σ.symm ⟨y, hy⟩) (R.filter (fun i => (σ i).val < y)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hiR, hlt⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | heq
          · exact Or.inr ⟨hiR, h⟩
          · left; apply σ.injective; simp [Fin.ext_iff, heq]
        · rintro (rfl | ⟨hiR, hlt⟩)
          · exact ⟨hmem, by simp⟩
          · exact ⟨hiR, by omega⟩
      dsimp only [rCnt]
      rw [hset, Finset.card_insert_of_notMem]
      simp
    · rw [add_zero]
      dsimp only [rCnt]
      congr 1; ext i; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hiR, hlt⟩
        refine ⟨hiR, ?_⟩
        by_contra hge
        have heq : (σ i).val = y := by omega
        have hieq : i = σ.symm ⟨y, hy⟩ := by apply σ.injective; simp [Fin.ext_iff, heq]
        rw [hieq] at hiR; exact hmem hiR
      · rintro ⟨hiR, hlt⟩; exact ⟨hiR, by omega⟩
  have hbCnt_step : ∀ y (hy : y < n),
      bCnt (y + 1) = bCnt y + (if σ.symm ⟨y, hy⟩ ∉ R then 1 else 0) := by
    intro y hy
    split_ifs with hmem
    · rw [add_zero]
      dsimp only [bCnt]
      congr 1; ext i; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hiB, hlt⟩
        refine ⟨hiB, ?_⟩
        by_contra hge
        have heq : (σ i).val = y := by omega
        have hieq : i = σ.symm ⟨y, hy⟩ := by apply σ.injective; simp [Fin.ext_iff, heq]
        have hi_notR := (Finset.mem_sdiff.mp hiB).2
        rw [hieq] at hi_notR; exact hi_notR hmem
      · rintro ⟨hiB, hlt⟩; exact ⟨hiB, by omega⟩
    · have hmem' : σ.symm ⟨y, hy⟩ ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩
      have hset : (Finset.univ \ R).filter (fun i => (σ i).val < y + 1) =
          insert (σ.symm ⟨y, hy⟩) ((Finset.univ \ R).filter (fun i => (σ i).val < y)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hiB, hlt⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | heq
          · exact Or.inr ⟨hiB, h⟩
          · left; apply σ.injective; simp [Fin.ext_iff, heq]
        · rintro (rfl | ⟨hiB, hlt⟩)
          · exact ⟨hmem', by simp⟩
          · exact ⟨hiB, by omega⟩
      dsimp only [bCnt]
      rw [hset, Finset.card_insert_of_notMem]
      simp
  have hrCnt_n : rCnt n = k := by
    simp [rCnt, k]
  have hbCnt_n : bCnt n = n - k := by
    simp [bCnt, Finset.card_sdiff, k]
  have hnoCB_step : ∀ (y : ℕ) (hy : y < n) (hy0 : 0 < y),
      σ.symm ⟨y - 1, by omega⟩ ∉ R →
      (blueWord D).getD (bCnt (y - 1)) true = false →
      σ.symm ⟨y, hy⟩ ∈ R →
      (redWord D).getD (rCnt y) false = false := by
    intro y hy hy0 hprevB hC hcurR
    by_contra hB
    have hBtrue : (redWord D).getD (rCnt y) false = true := by
      cases h : (redWord D).getD (rCnt y) false <;> simp_all
    let xC := σ.symm ⟨y - 1, by omega⟩
    let xB := σ.symm ⟨y, hy⟩
    have hpxB : (p xB).val = rCnt y := by
      have := hrCnt_eq_rank xB hcurR
      simpa [xB] using this.symm
    have hpxB_lt : rCnt y < k := by
      rw [← hpxB]; exact (shiftPerm_lt_card_iff σ R xB).mpr hcurR
    have hpxC : (p xC).val = k + bCnt (y - 1) := by
      have h1 := hbCnt_eq_rank xC hprevB
      have hge : k ≤ (p xC).val := by
        have hnot : ¬ (p xC).val < k := (shiftPerm_lt_card_iff σ R xC).not.mpr hprevB
        omega
      have hσxC : (σ xC).val = y - 1 := by simp [xC]
      rw [hσxC] at h1; omega
    have hpxC_lt : bCnt (y - 1) < n - k := by
      have := (p xC).isLt; omega
    have hpsB : p.symm ⟨rCnt y, by omega⟩ = xB := by
      apply p.injective; simp [Fin.ext_iff, hpxB]
    have hpsC : p.symm ⟨k + bCnt (y - 1), by omega⟩ = xC := by
      apply p.injective; simp [Fin.ext_iff, hpxC]
    rcases hred_at (rCnt y) hpxB_lt hBtrue with ⟨xA, hxA_R, hxA_lt, hσA_lt⟩
    rw [hpsB] at hxA_lt hσA_lt
    rcases hblue_at (bCnt (y - 1)) hpxC_lt hC with ⟨xD, hxD_B, hxC_lt, hσC_lt⟩
    rw [hpsC] at hxC_lt hσC_lt
    have hσC : (σ xC).val = y - 1 := by simp [xC]
    have hσB : (σ xB).val = y := by simp [xB]
    have hσA_lt_C : σ xA < σ xC := by
      have hne : σ xA ≠ σ xC := by
        intro h; have h1 := σ.injective h; rw [h1] at hxA_R; exact hprevB hxA_R
      have hv_ne : (σ xA).val ≠ y - 1 := fun h => hne (Fin.ext (by omega))
      have hv_lt : (σ xA).val < y := by have := Fin.lt_def.mp hσA_lt; omega
      exact Fin.lt_def.mpr (by omega)
    have hσB_lt_D : σ xB < σ xD := by
      have hne : σ xD ≠ σ xB := by
        intro h; have h1 := σ.injective h; rw [h1] at hxD_B; exact hxD_B hcurR
      have hv_ne : (σ xD).val ≠ y := fun h => hne (Fin.ext (by omega))
      have hv_gt : y - 1 < (σ xD).val := by have := Fin.lt_def.mp hσC_lt; omega
      exact Fin.lt_def.mpr (by omega)
    have hCB_lt : σ xC < σ xB := Fin.lt_def.mpr (by omega)
    rcases lt_trichotomy xC xB with hlt | heq | hgt
    · exact not_lt.mpr (le_of_lt (no_red_NE_blue h1324 hprevB hcurR hlt)) hCB_lt
    · have hcurR' : xB ∈ R := hcurR
      rw [← heq] at hcurR'; exact hprevB hcurR'
    · exact h1324 xA xB xC xD hxA_lt hgt hxC_lt ⟨hσA_lt_C, hCB_lt, hσB_lt_D⟩
  have hdrop : ∀ (m : ℕ) (hm : m ≤ n) (lc : Bool),
      (lc = true → ∃ hpos : 0 < n - m, σ.symm ⟨n - m - 1, by omega⟩ ∉ R ∧
        (blueWord D).getD (bCnt (n - m - 1)) true = false) →
      isNoCBInterleaving lc ((redWord D).drop (rCnt (n - m))) ((blueWord D).drop (bCnt (n - m)))
        ((List.ofFn (colorWordY σ)).drop (n - m)) = true := by
    intro m
    induction m with
    | zero =>
      intro _ lc _
      have h1 : (redWord D).drop (rCnt (n - 0)) = [] := by
        rw [Nat.sub_zero, hrCnt_n, List.drop_eq_nil_iff, redWord_length]; exact le_refl _
      have h2 : (blueWord D).drop (bCnt (n - 0)) = [] := by
        rw [Nat.sub_zero, hbCnt_n, List.drop_eq_nil_iff, blueWord_length]; exact le_refl _
      have h3 : (List.ofFn (colorWordY σ)).drop (n - 0) = [] := by
        rw [Nat.sub_zero, List.drop_eq_nil_iff, List.length_ofFn]
      rw [h1, h2, h3]; rfl
    | succ m ih =>
      intro hm lc hlc
      set y := n - (m + 1)
      have hy : y < n := by omega
      have hy1 : n - m = y + 1 := by omega
      have hdrop_cw : (List.ofFn (colorWordY σ)).drop y =
          colorWordY σ ⟨y, hy⟩ :: (List.ofFn (colorWordY σ)).drop (y + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hy])]
        simp
      rw [hdrop_cw]
      by_cases hyR : σ.symm ⟨y, hy⟩ ∈ R
      · have hcw : colorWordY σ ⟨y, hy⟩ = false := by simp [colorWordY, R, hyR]
        have hr_lt : rCnt y < (redWord D).length := by
          rw [redWord_length]
          have h1 := hrCnt_eq_rank (σ.symm ⟨y, hy⟩) hyR
          have h2 : (p (σ.symm ⟨y, hy⟩)).val < k := (shiftPerm_lt_card_iff σ R _).mpr hyR
          have hσy : (σ (σ.symm ⟨y, hy⟩)).val = y := by simp
          rw [hσy] at h1
          change rCnt y < k
          omega
        have hdrop_r : (redWord D).drop (rCnt y) =
            (redWord D).getD (rCnt y) false :: (redWord D).drop (rCnt y + 1) := by
          rw [List.drop_eq_getElem_cons hr_lt]
          congr 1
          simp [List.getD_eq_getElem?_getD, hr_lt]
        rw [hcw, hdrop_r]
        simp only [isNoCBInterleaving, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · cases lc with
          | false => rfl
          | true =>
            rcases hlc rfl with ⟨hy0, hprevB, hC⟩
            rw [hnoCB_step y hy hy0 hprevB hC hyR]; rfl
        · have hr1 : rCnt (y + 1) = rCnt y + 1 := by rw [hrCnt_step y hy]; simp [hyR]
          have hb1 : bCnt (y + 1) = bCnt y := by rw [hbCnt_step y hy]; simp [hyR]
          have hrec := ih (by omega) false (by simp)
          rw [hy1, hr1, hb1] at hrec
          exact hrec
      · have hcw : colorWordY σ ⟨y, hy⟩ = true := by simp [colorWordY, R, hyR]
        have hb_lt : bCnt y < (blueWord D).length := by
          rw [blueWord_length]
          have h1 := hbCnt_eq_rank (σ.symm ⟨y, hy⟩) hyR
          have h2 := (p (σ.symm ⟨y, hy⟩)).isLt
          have h3 : k ≤ (p (σ.symm ⟨y, hy⟩)).val := by
            have hnot : ¬ (p (σ.symm ⟨y, hy⟩)).val < k := (shiftPerm_lt_card_iff σ R _).not.mpr hyR
            omega
          have hσy : (σ (σ.symm ⟨y, hy⟩)).val = y := by simp
          rw [hσy] at h1
          change bCnt y < n - k
          omega
        have hdrop_b : (blueWord D).drop (bCnt y) =
            (blueWord D).getD (bCnt y) true :: (blueWord D).drop (bCnt y + 1) := by
          rw [List.drop_eq_getElem_cons hb_lt]
          congr 1
          simp [List.getD_eq_getElem?_getD, hb_lt]
        rw [hcw, hdrop_b]
        simp only [isNoCBInterleaving]
        have hr1 : rCnt (y + 1) = rCnt y := by rw [hrCnt_step y hy]; simp [hyR]
        have hb1 : bCnt (y + 1) = bCnt y + 1 := by rw [hbCnt_step y hy]; simp [hyR]
        have hrec := ih (by omega) (!((blueWord D).getD (bCnt y) true)) (fun hnot => by
          refine ⟨by omega, ?_, ?_⟩
          · simpa [hy1] using hyR
          · simpa [hy1, Bool.not_eq_true'] using hnot)
        rw [hy1, hr1, hb1] at hrec
        exact hrec
  have h0 := hdrop n (le_refl n) false (by simp)
  have hr0 : rCnt 0 = 0 := by simp [rCnt]
  have hb0 : bCnt 0 = 0 := by simp [bCnt]
  simpa [Nat.sub_self, hr0, hb0] using h0

theorem domino_colorWordY_injective {n : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (h₁ : Avoids1324 σ₁) (h₂ : Avoids1324 σ₂)
    (hD : dominoOf σ₁ h₁ = dominoOf σ₂ h₂)
    (hW : colorWordY σ₁ = colorWordY σ₂) : σ₁ = σ₂ := by
  have hp : shiftPerm σ₁ (greedyRed σ₁) = shiftPerm σ₂ (greedyRed σ₂) := by
    have := congrArg (fun D => D.1.1) hD; exact this
  have hk : (greedyRed σ₁).card = (greedyRed σ₂).card := by
    have := congrArg (fun D => D.1.2.val) hD; exact this
  have hR : greedyRed σ₁ = greedyRed σ₂ := by
    ext i
    rw [← shiftPerm_lt_card_iff σ₁, ← shiftPerm_lt_card_iff σ₂, hp, hk]
  have hRedY : (greedyRed σ₁).image σ₁ = (greedyRed σ₂).image σ₂ := by
    ext y
    have hcw : colorWordY σ₁ y = colorWordY σ₂ y := congrFun hW y
    simp only [colorWordY, decide_eq_decide] at hcw
    constructor <;> intro hy
    · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx' : σ₂.symm (σ₁ x) ∈ greedyRed σ₂ := by
        by_contra hnot
        have : σ₁.symm (σ₁ x) ∉ greedyRed σ₁ := hcw.mpr hnot
        simp [hx] at this
      exact Finset.mem_image.mpr ⟨σ₂.symm (σ₁ x), hx', by simp⟩
    · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx' : σ₁.symm (σ₂ x) ∈ greedyRed σ₁ := by
        by_contra hnot
        have : σ₂.symm (σ₂ x) ∉ greedyRed σ₂ := hcw.mp hnot
        simp [hx] at this
      exact Finset.mem_image.mpr ⟨σ₁.symm (σ₂ x), hx', by simp⟩
  have hBlueY : (Finset.univ \ greedyRed σ₁).image σ₁ = (Finset.univ \ greedyRed σ₂).image σ₂ := by
    ext y
    have hcw : colorWordY σ₁ y = colorWordY σ₂ y := congrFun hW y
    simp only [colorWordY, decide_eq_decide] at hcw
    constructor <;> intro hy
    · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxnot : x ∉ greedyRed σ₁ := (Finset.mem_sdiff.mp hx).2
      have hx' : σ₂.symm (σ₁ x) ∉ greedyRed σ₂ := hcw.mp (by simpa using hxnot)
      exact Finset.mem_image.mpr ⟨σ₂.symm (σ₁ x), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx'⟩, by simp⟩
    · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxnot : x ∉ greedyRed σ₂ := (Finset.mem_sdiff.mp hx).2
      have hx' : σ₁.symm (σ₂ x) ∉ greedyRed σ₁ := hcw.mpr (by simpa using hxnot)
      exact Finset.mem_image.mpr ⟨σ₁.symm (σ₂ x), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx'⟩, by simp⟩
  ext x
  have hpx : (shiftPermFun σ₁ (greedyRed σ₁) x).val = (shiftPermFun σ₂ (greedyRed σ₂) x).val := by
    have := congrArg (fun q => (q x).val) hp; exact this
  unfold shiftPermFun at hpx
  by_cases hx : x ∈ greedyRed σ₁
  · have hx2 : x ∈ greedyRed σ₂ := hR ▸ hx
    simp only [hx, hx2, ↓reduceDIte] at hpx
    rw [hRedY] at hpx
    have hm1 : σ₁ x ∈ (greedyRed σ₂).image σ₂ := hRedY ▸ Finset.mem_image_of_mem σ₁ hx
    have hm2 : σ₂ x ∈ (greedyRed σ₂).image σ₂ := Finset.mem_image_of_mem σ₂ hx2
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h => hne (congrArg Fin.val h))) with hlt | hgt
    · exact ne_of_lt (rankIn_strictMono hm1 hm2 (Fin.lt_def.mpr hlt)) hpx
    · exact ne_of_gt (rankIn_strictMono hm2 hm1 (Fin.lt_def.mpr hgt)) hpx
  · have hx2 : x ∉ greedyRed σ₂ := hR ▸ hx
    simp only [hx, hx2, ↓reduceDIte] at hpx
    rw [hk, hBlueY] at hpx
    have hreq : rankIn ((Finset.univ \ greedyRed σ₂).image σ₂) (σ₁ x) =
        rankIn ((Finset.univ \ greedyRed σ₂).image σ₂) (σ₂ x) := by omega
    have hm1 : σ₁ x ∈ (Finset.univ \ greedyRed σ₂).image σ₂ :=
      hBlueY ▸ Finset.mem_image_of_mem σ₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
    have hm2 : σ₂ x ∈ (Finset.univ \ greedyRed σ₂).image σ₂ :=
      Finset.mem_image_of_mem σ₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx2⟩)
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h => hne (congrArg Fin.val h))) with hlt | hgt
    · exact ne_of_lt (rankIn_strictMono hm1 hm2 (Fin.lt_def.mpr hlt)) hreq
    · exact ne_of_gt (rankIn_strictMono hm2 hm1 (Fin.lt_def.mpr hgt)) hreq

theorem card_av1324_le_sum_domino (n : ℕ) :
    Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } ≤
      ∑ D : Domino n, noCBCount false (redWord D) (blueWord D) := by
  let Fiber (D : Domino n) : Type :=
    { f : Fin ((redWord D).length + (blueWord D).length) → Bool //
      isNoCBInterleaving false (redWord D) (blueWord D) (List.ofFn f) = true }
  have hlenD : ∀ D : Domino n, (redWord D).length + (blueWord D).length = n := fun D => by
    rw [redWord_length, blueWord_length]
    have := D.1.2.isLt; omega
  let toSig : { σ : Equiv.Perm (Fin n) // Avoids1324 σ } → Sigma Fiber := fun s =>
    let D := dominoOf s.1 s.2
    let f : Fin ((redWord D).length + (blueWord D).length) → Bool :=
      fun i => colorWordY s.1 ⟨i.val, lt_of_lt_of_eq i.isLt (hlenD D)⟩
    have hof : List.ofFn f = List.ofFn (colorWordY s.1) := by
      apply List.ext_getElem <;> simp [f, hlenD D]
    ⟨D, ⟨f, by rw [hof]; exact colorWordY_isNoCB s.1 s.2⟩⟩
  have hinj : Function.Injective toSig := by
    intro s₁ s₂ heq
    have hD : dominoOf s₁.1 s₁.2 = dominoOf s₂.1 s₂.2 := congrArg Sigma.fst heq
    have hF_list : List.ofFn (colorWordY s₁.1) = List.ofFn (colorWordY s₂.1) := by
      have hsub := congrArg (fun x => List.ofFn x.2.1) heq
      have h1 : List.ofFn (toSig s₁).2.1 = List.ofFn (colorWordY s₁.1) := by
        apply List.ext_getElem <;> simp [toSig, hlenD]
      have h2 : List.ofFn (toSig s₂).2.1 = List.ofFn (colorWordY s₂.1) := by
        apply List.ext_getElem <;> simp [toSig, hlenD]
      rw [← h1, ← h2]; exact hsub
    have hW : colorWordY s₁.1 = colorWordY s₂.1 := by
      funext y
      have := congrArg (fun l => l.getD y.val false) hF_list
      simpa [List.getD_eq_getElem?_getD, y.isLt] using this
    exact Subtype.ext (domino_colorWordY_injective s₁.2 s₂.2 hD hW)
  have h1 : Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } ≤ Fintype.card (Sigma Fiber) :=
    Fintype.card_le_of_injective toSig hinj
  rw [Fintype.card_sigma] at h1
  refine le_trans h1 (Finset.sum_le_sum fun D _ => ?_)
  rw [Fintype.card_subtype]
  exact card_noCBInterleaving_le false (redWord D) (blueWord D)

end Av1324C30aUB
