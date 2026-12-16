module

public import C30a.Defs
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
import C30a.CertData0

@[expose] public section

namespace Av1324C30aUB


theorem bitAt_le_one (pad : Bool) (l : List Bool) (i : ℕ) : bitAt pad l i ≤ 1 := by
  unfold bitAt; split_ifs <;> omega

theorem win6_lt_64 (pad : Bool) (l : List Bool) : win6 pad l < 64 := by
  unfold win6
  have h0 := bitAt_le_one pad l 0
  have h1 := bitAt_le_one pad l 1
  have h2 := bitAt_le_one pad l 2
  have h3 := bitAt_le_one pad l 3
  have h4 := bitAt_le_one pad l 4
  have h5 := bitAt_le_one pad l 5
  omega

theorem win6_head_bit (pad : Bool) (x : Bool) (xs : List Bool) :
    (win6 pad (x :: xs) / 32) % 2 = if x then 1 else 0 := by
  unfold win6 bitAt
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  set b1 := if xs.getD 0 pad then 1 else 0
  set b2 := if xs.getD 1 pad then 1 else 0
  set b3 := if xs.getD 2 pad then 1 else 0
  set b4 := if xs.getD 3 pad then 1 else 0
  set b5 := if xs.getD 4 pad then 1 else 0
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have hb3 : b3 ≤ 1 := by dsimp [b3]; split_ifs <;> omega
  have hb4 : b4 ≤ 1 := by dsimp [b4]; split_ifs <;> omega
  have hb5 : b5 ≤ 1 := by dsimp [b5]; split_ifs <;> omega
  cases x <;> dsimp <;> omega

theorem win6_tail_eq (pad : Bool) (x : Bool) (xs : List Bool) :
    win6 pad xs = (win6 pad (x :: xs) * 2) % 64 ∨
    win6 pad xs = (win6 pad (x :: xs) * 2 + 1) % 64 := by
  unfold win6 bitAt
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  set b0 := if x then 1 else 0
  set b1 := if xs.getD 0 pad then 1 else 0
  set b2 := if xs.getD 1 pad then 1 else 0
  set b3 := if xs.getD 2 pad then 1 else 0
  set b4 := if xs.getD 3 pad then 1 else 0
  set b5 := if xs.getD 4 pad then 1 else 0
  set b6 := if xs.getD 5 pad then 1 else 0
  have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have hb3 : b3 ≤ 1 := by dsimp [b3]; split_ifs <;> omega
  have hb4 : b4 ≤ 1 := by dsimp [b4]; split_ifs <;> omega
  have hb5 : b5 ≤ 1 := by dsimp [b5]; split_ifs <;> omega
  have hb6 : b6 = 0 ∨ b6 = 1 := by dsimp [b6]; split_ifs <;> simp
  rcases hb6 with h6 | h6
  · left; omega
  · right; omega

theorem win6_next_head_bit (pad : Bool) (xs : List Bool) :
    (win6 pad xs / 32) % 2 = if xs.getD 0 pad then 1 else 0 := by
  cases xs with
  | nil =>
    unfold win6 bitAt
    cases pad <;> decide
  | cons y ys =>
    simpa [List.getD_cons_zero] using win6_head_bit pad y ys

theorem countAA_cons (u0 : Bool) (us : List Bool) :
    countAA (u0 :: us) = countAA us + (if !u0 && !(us.getD 0 false) then 1 else 0) := by
  cases us with
  | nil => cases u0 <;> rfl
  | cons u1 us' =>
    simp only [countAA, List.getD_cons_zero]; omega

theorem countDD_cons (v0 : Bool) (vs : List Bool) :
    countDD (v0 :: vs) = countDD vs + (if v0 && vs.getD 0 true then 1 else 0) := by
  cases vs with
  | nil => cases v0 <;> rfl
  | cons v1 vs' =>
    simp only [countDD, List.getD_cons_zero]; omega

theorem checkRows_sound {g0 g1 : Grid64} {lc : Bool} {uStart count : ℕ}
    (h : checkRows g0 g1 lc uStart count = true) {uw vw : ℕ}
    (hu1 : uStart ≤ uw) (hu2 : uw < uStart + count) (hv : vw < 64) :
    checkState g0 g1 lc uw vw = true := by
  have h1 := List.all_eq_true.mp h (uw - uStart) (List.mem_range.mpr (by omega))
  have heq : uStart + (uw - uStart) = uw := by omega
  rw [heq] at h1
  exact List.all_eq_true.mp h1 vw (List.mem_range.mpr hv)

theorem supermartingale_bound {g0 g1 : Grid64}
    (hcert : ∀ (lc : Bool) (uw vw : ℕ), uw < 64 → vw < 64 → checkState g0 g1 lc uw vw = true) :
    ∀ (N : ℕ) (lastC : Bool) (u v : List Bool),
      u.length + v.length ≤ N →
      (noCBCount lastC u v : ℝ) * (CERT_SCALE : ℝ) ≤
        (gridGet (if lastC then g1 else g0) (win6 false u) (win6 true v) : ℝ) *
          ((LAM_NUM : ℝ) / (LAM_DEN : ℝ)) ^ (u.length + v.length) *
          ((ALPHA_NUM : ℝ) / (ALPHA_DEN : ℝ)) ^ (countAA u + countDD v) := by
  set lam : ℝ := (LAM_NUM : ℝ) / (LAM_DEN : ℝ)
  set alp : ℝ := (ALPHA_NUM : ℝ) / (ALPHA_DEN : ℝ)
  have hlam_ge1 : 1 ≤ lam := by unfold lam LAM_NUM LAM_DEN; norm_num
  have halp_ge1 : 1 ≤ alp := by unfold alp ALPHA_NUM ALPHA_DEN; norm_num
  have hlam_pos : 0 < lam := by linarith
  have halp_pos : 0 < alp := by linarith
  have hsc_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by unfold CERT_SCALE; positivity
  intro N
  induction N with
  | zero =>
    intro lastC u v hle
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu; subst hv
    have hst := hcert lastC (win6 false []) (win6 true []) (win6_lt_64 _ _) (win6_lt_64 _ _)
    simp only [checkState, Bool.and_eq_true, decide_eq_true_eq] at hst
    have hp_ge : (CERT_SCALE : ℝ) ≤ (gridGet (if lastC then g1 else g0) (win6 false []) (win6 true []) : ℝ) := by
      exact_mod_cast hst.1.1
    simp only [noCBCount, countAA, countDD, List.length_nil, add_zero, pow_zero,
               Nat.cast_one, one_mul, mul_one]
    exact hp_ge
  | succ N ih =>
    intro lastC u v hle
    cases u with
    | nil =>
      have hst := hcert lastC (win6 false []) (win6 true v) (win6_lt_64 _ _) (win6_lt_64 _ _)
      simp only [checkState, Bool.and_eq_true, decide_eq_true_eq] at hst
      have hp_ge : (CERT_SCALE : ℝ) ≤ (gridGet (if lastC then g1 else g0) (win6 false []) (win6 true v) : ℝ) := by
        exact_mod_cast hst.1.1
      have hpow1 : 1 ≤ lam ^ (([] : List Bool).length + v.length) := one_le_pow₀ hlam_ge1
      have hpow2 : 1 ≤ alp ^ (countAA [] + countDD v) := one_le_pow₀ halp_ge1
      simp only [noCBCount, Nat.cast_one, one_mul]
      calc (CERT_SCALE : ℝ)
          ≤ (gridGet (if lastC then g1 else g0) (win6 false []) (win6 true v) : ℝ) := hp_ge
        _ = (gridGet (if lastC then g1 else g0) (win6 false []) (win6 true v) : ℝ) * 1 * 1 := by ring
        _ ≤ _ := by
          have hnonneg : (0 : ℝ) ≤ (gridGet (if lastC then g1 else g0) (win6 false []) (win6 true v) : ℝ) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hnonneg) hpow2 (by norm_num) (by positivity)
    | cons u0 us =>
      cases v with
      | nil =>
        have hst := hcert lastC (win6 false (u0 :: us)) (win6 true []) (win6_lt_64 _ _) (win6_lt_64 _ _)
        simp only [checkState, Bool.and_eq_true, decide_eq_true_eq] at hst
        have hp_ge : (CERT_SCALE : ℝ) ≤ (gridGet (if lastC then g1 else g0) (win6 false (u0 :: us)) (win6 true []) : ℝ) := by
          exact_mod_cast hst.1.1
        have hpow1 : 1 ≤ lam ^ ((u0 :: us).length + ([] : List Bool).length) := one_le_pow₀ hlam_ge1
        have hpow2 : 1 ≤ alp ^ (countAA (u0 :: us) + countDD []) := one_le_pow₀ halp_ge1
        simp only [noCBCount, Nat.cast_one, one_mul]
        calc (CERT_SCALE : ℝ)
            ≤ (gridGet (if lastC then g1 else g0) (win6 false (u0 :: us)) (win6 true []) : ℝ) := hp_ge
          _ = (gridGet (if lastC then g1 else g0) (win6 false (u0 :: us)) (win6 true []) : ℝ) * 1 * 1 := by ring
          _ ≤ _ := by
            have hnonneg : (0 : ℝ) ≤ (gridGet (if lastC then g1 else g0) (win6 false (u0 :: us)) (win6 true []) : ℝ) := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hnonneg) hpow2 (by norm_num) (by positivity)
      | cons v0 vs =>
        set uw := win6 false (u0 :: us)
        set vw := win6 true (v0 :: vs)
        set uw' := win6 false us
        set vw' := win6 true vs
        have huw_lt : uw < 64 := win6_lt_64 _ _
        have hvw_lt : vw < 64 := win6_lt_64 _ _
        have hst := hcert lastC uw vw huw_lt hvw_lt
        have hst_parts := Bool.and_eq_true _ _ |>.mp hst
        have hineq_nat :
            (if lastC && ((uw / 32) % 2 == 1) then 0
             else
               let uw0 := (uw * 2) % 64
               let uw1 := (uw * 2 + 1) % 64
               let m0 := if (uw / 32) % 2 == 0 && (uw0 / 32) % 2 == 0 then ALPHA_DEN else ALPHA_NUM
               let m1 := if (uw / 32) % 2 == 0 && (uw1 / 32) % 2 == 0 then ALPHA_DEN else ALPHA_NUM
               max (LAM_DEN * m0 * gridGet g0 uw0 vw) (LAM_DEN * m1 * gridGet g0 uw1 vw)) +
            (let gNextV := if (vw / 32) % 2 == 0 then g1 else g0
             let vw0 := (vw * 2) % 64
             let vw1 := (vw * 2 + 1) % 64
             let mv0 := if (vw / 32) % 2 == 1 && (vw0 / 32) % 2 == 1 then ALPHA_DEN else ALPHA_NUM
             let mv1 := if (vw / 32) % 2 == 1 && (vw1 / 32) % 2 == 1 then ALPHA_DEN else ALPHA_NUM
             max (LAM_DEN * mv0 * gridGet gNextV uw vw0) (LAM_DEN * mv1 * gridGet gNextV uw vw1)) ≤
            LAM_NUM * ALPHA_NUM * gridGet (if lastC then g1 else g0) uw vw :=
          decide_eq_true_eq.mp hst_parts.2
        have hu0_bit : (uw / 32) % 2 = if u0 then 1 else 0 := win6_head_bit false u0 us
        have hv0_bit : (vw / 32) % 2 = if v0 then 1 else 0 := win6_head_bit true v0 vs
        have hu1_bit : (uw' / 32) % 2 = if us.getD 0 false then 1 else 0 := win6_next_head_bit false us
        have hv1_bit : (vw' / 32) % 2 = if vs.getD 0 true then 1 else 0 := win6_next_head_bit true vs
        have hlen_u : us.length + (v0 :: vs).length ≤ N := by simp at hle ⊢; omega
        have hlen_v : (u0 :: us).length + vs.length ≤ N := by simp at hle ⊢; omega
        have hlen_eq_u : (u0 :: us).length + (v0 :: vs).length = (us.length + (v0 :: vs).length) + 1 := by simp; omega
        have hlen_eq_v : (u0 :: us).length + (v0 :: vs).length = ((u0 :: us).length + vs.length) + 1 := by simp; omega
        set cU : ℕ :=
          if lastC && ((uw / 32) % 2 == 1) then 0
          else
            let uw0 := (uw * 2) % 64
            let uw1 := (uw * 2 + 1) % 64
            let m0 := if (uw / 32) % 2 == 0 && (uw0 / 32) % 2 == 0 then ALPHA_DEN else ALPHA_NUM
            let m1 := if (uw / 32) % 2 == 0 && (uw1 / 32) % 2 == 0 then ALPHA_DEN else ALPHA_NUM
            max (LAM_DEN * m0 * gridGet g0 uw0 vw) (LAM_DEN * m1 * gridGet g0 uw1 vw)
        set cV : ℕ :=
          let gNextV := if (vw / 32) % 2 == 0 then g1 else g0
          let vw0 := (vw * 2) % 64
          let vw1 := (vw * 2 + 1) % 64
          let mv0 := if (vw / 32) % 2 == 1 && (vw0 / 32) % 2 == 1 then ALPHA_DEN else ALPHA_NUM
          let mv1 := if (vw / 32) % 2 == 1 && (vw1 / 32) % 2 == 1 then ALPHA_DEN else ALPHA_NUM
          max (LAM_DEN * mv0 * gridGet gNextV uw vw0) (LAM_DEN * mv1 * gridGet gNextV uw vw1)
        have hineq_r : (cU : ℝ) + (cV : ℝ) ≤
            (LAM_NUM : ℝ) * (ALPHA_NUM : ℝ) * (gridGet (if lastC then g1 else g0) uw vw : ℝ) := by
          have : cU + cV ≤ LAM_NUM * ALPHA_NUM * gridGet (if lastC then g1 else g0) uw vw := hineq_nat
          exact_mod_cast this
        have hu_branch : ((if lastC && u0 then 0 else noCBCount false us (v0 :: vs) : ℕ) : ℝ) * (CERT_SCALE : ℝ) ≤
            ((cU : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ))) *
              lam ^ ((u0 :: us).length + (v0 :: vs).length) *
              alp ^ (countAA (u0 :: us) + countDD (v0 :: vs)) := by
          by_cases hcb : lastC && u0
          · simp only [hcb, ↓reduceIte, Nat.cast_zero, zero_mul]; positivity
          · simp only [hcb]
            have hcb_bit : (lastC && ((uw / 32) % 2 == 1)) = false := by
              rw [hu0_bit]; cases lastC <;> cases u0 <;> simp at hcb ⊢
            have ih_u := ih false us (v0 :: vs) hlen_u
            simp only [Bool.false_eq_true, ↓reduceIte] at ih_u
            set isAA : Bool := !u0 && !(us.getD 0 false)
            set multU : ℕ := if isAA then ALPHA_DEN else ALPHA_NUM
            have hmultU_le : LAM_DEN * multU * gridGet g0 uw' vw ≤ cU := by
              have hbit_eq : ((uw / 32) % 2 == 0 && (uw' / 32) % 2 == 0) = isAA := by
                rw [hu0_bit, hu1_bit]
                dsimp only [isAA]
                cases u0 <;> cases us.getD 0 false <;> rfl
              dsimp only [cU]
              rw [hcb_bit]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rcases win6_tail_eq false u0 us with htail | htail
              · change uw' = (uw * 2) % 64 at htail
                rw [← htail, hbit_eq]
                exact le_max_left _ _
              · change uw' = (uw * 2 + 1) % 64 at htail
                rw [← htail, hbit_eq]
                exact le_max_right _ _
            have hmultU_r : (LAM_DEN : ℝ) * (multU : ℝ) * (gridGet g0 uw' vw : ℝ) ≤ (cU : ℝ) := by
              exact_mod_cast hmultU_le
            have hpow_u : lam ^ ((u0 :: us).length + (v0 :: vs).length) =
                lam * lam ^ (us.length + (v0 :: vs).length) := by rw [hlen_eq_u, pow_succ, mul_comm]
            have hcnt_u : countAA (u0 :: us) + countDD (v0 :: vs) =
                (countAA us + countDD (v0 :: vs)) + (if isAA then 1 else 0) := by
              rw [countAA_cons]; dsimp only [isAA]; omega
            have hfactor : (gridGet g0 uw' vw : ℝ) ≤
                ((cU : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ))) * lam * alp ^ (if isAA then 1 else 0) := by
              have hln : (0 : ℝ) < (LAM_NUM : ℝ) := by unfold LAM_NUM; positivity
              have hld : (0 : ℝ) < (LAM_DEN : ℝ) := by unfold LAM_DEN; positivity
              have han : (0 : ℝ) < (ALPHA_NUM : ℝ) := by unfold ALPHA_NUM; positivity
              have had : (0 : ℝ) < (ALPHA_DEN : ℝ) := by unfold ALPHA_DEN; positivity
              cases his : isAA
              · simp only [his, multU, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one] at hmultU_r ⊢
                unfold lam; field_simp; nlinarith
              · simp only [his, multU, ↓reduceIte, pow_one] at hmultU_r ⊢
                unfold lam alp; field_simp; nlinarith
            rw [hpow_u, hcnt_u, pow_add alp]
            calc (noCBCount false us (v0 :: vs) : ℝ) * (CERT_SCALE : ℝ)
                ≤ (gridGet g0 uw' vw : ℝ) * lam ^ (us.length + (v0 :: vs).length) *
                    alp ^ (countAA us + countDD (v0 :: vs)) := ih_u
              _ ≤ (((cU : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ))) * lam * alp ^ (if isAA then 1 else 0)) *
                    lam ^ (us.length + (v0 :: vs).length) *
                    alp ^ (countAA us + countDD (v0 :: vs)) := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hfactor (by positivity)) (by positivity)
              _ = ((cU : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ))) *
                    (lam * lam ^ (us.length + (v0 :: vs).length)) *
                    (alp ^ (countAA us + countDD (v0 :: vs)) * alp ^ (if isAA then 1 else 0)) := by ring
        have hv_branch : (noCBCount (!v0) (u0 :: us) vs : ℝ) * (CERT_SCALE : ℝ) ≤
            ((cV : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ))) *
              lam ^ ((u0 :: us).length + (v0 :: vs).length) *
              alp ^ (countAA (u0 :: us) + countDD (v0 :: vs)) := by
          have ih_v := ih (!v0) (u0 :: us) vs hlen_v
          set isDD : Bool := v0 && vs.getD 0 true
          set multV : ℕ := if isDD then ALPHA_DEN else ALPHA_NUM
          have hgNext_eq : (if (vw / 32) % 2 == 0 then g1 else g0) = (if !v0 then g1 else g0) := by
            rw [hv0_bit]; cases v0 <;> rfl
          have hmultV_le : LAM_DEN * multV * gridGet (if !v0 then g1 else g0) uw vw' ≤ cV := by
            have hbit_eq : ((vw / 32) % 2 == 1 && (vw' / 32) % 2 == 1) = isDD := by
              rw [hv0_bit, hv1_bit]
              dsimp only [isDD]
              cases v0 <;> cases vs.getD 0 true <;> rfl
            dsimp only [cV]
            rw [hgNext_eq]
            rcases win6_tail_eq true v0 vs with htail | htail
            · change vw' = (vw * 2) % 64 at htail
              rw [← htail, hbit_eq]
              exact le_max_left _ _
            · change vw' = (vw * 2 + 1) % 64 at htail
              rw [← htail, hbit_eq]
              exact le_max_right _ _
          have hmultV_r : (LAM_DEN : ℝ) * (multV : ℝ) * (gridGet (if !v0 then g1 else g0) uw vw' : ℝ) ≤ (cV : ℝ) := by
            exact_mod_cast hmultV_le
          have hpow_v : lam ^ ((u0 :: us).length + (v0 :: vs).length) =
              lam * lam ^ ((u0 :: us).length + vs.length) := by rw [hlen_eq_v, pow_succ, mul_comm]
          have hcnt_v : countAA (u0 :: us) + countDD (v0 :: vs) =
              (countAA (u0 :: us) + countDD vs) + (if isDD then 1 else 0) := by
            rw [countDD_cons]; dsimp only [isDD]; omega
          have hfactor : (gridGet (if !v0 then g1 else g0) uw vw' : ℝ) ≤
              ((cV : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ))) * lam * alp ^ (if isDD then 1 else 0) := by
            have hln : (0 : ℝ) < (LAM_NUM : ℝ) := by unfold LAM_NUM; positivity
            have hld : (0 : ℝ) < (LAM_DEN : ℝ) := by unfold LAM_DEN; positivity
            have han : (0 : ℝ) < (ALPHA_NUM : ℝ) := by unfold ALPHA_NUM; positivity
            have had : (0 : ℝ) < (ALPHA_DEN : ℝ) := by unfold ALPHA_DEN; positivity
            cases his : isDD
            · simp only [his, multV, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one] at hmultV_r ⊢
              unfold lam; field_simp; nlinarith
            · simp only [his, multV, ↓reduceIte, pow_one] at hmultV_r ⊢
              unfold lam alp; field_simp; nlinarith
          rw [hpow_v, hcnt_v, pow_add alp]
          calc (noCBCount (!v0) (u0 :: us) vs : ℝ) * (CERT_SCALE : ℝ)
              ≤ (gridGet (if !v0 then g1 else g0) uw vw' : ℝ) * lam ^ ((u0 :: us).length + vs.length) *
                  alp ^ (countAA (u0 :: us) + countDD vs) := ih_v
            _ ≤ (((cV : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ))) * lam * alp ^ (if isDD then 1 else 0)) *
                  lam ^ ((u0 :: us).length + vs.length) *
                  alp ^ (countAA (u0 :: us) + countDD vs) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hfactor (by positivity)) (by positivity)
            _ = ((cV : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ))) *
                  (lam * lam ^ ((u0 :: us).length + vs.length)) *
                  (alp ^ (countAA (u0 :: us) + countDD vs) * alp ^ (if isDD then 1 else 0)) := by ring
        have hsum_le : ((cU : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ))) +
            ((cV : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ))) ≤
            (gridGet (if lastC then g1 else g0) uw vw : ℝ) := by
          have hden : (0 : ℝ) < (LAM_NUM : ℝ) * (ALPHA_NUM : ℝ) := by unfold LAM_NUM ALPHA_NUM; positivity
          rw [← add_div, div_le_iff₀ hden]; linarith
        simp only [noCBCount, Nat.cast_add, add_mul]
        calc ((if lastC && u0 then 0 else noCBCount false us (v0 :: vs) : ℕ) : ℝ) * (CERT_SCALE : ℝ) +
             (noCBCount (!v0) (u0 :: us) vs : ℝ) * (CERT_SCALE : ℝ)
            ≤ (((cU : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ))) +
               ((cV : ℝ) / ((LAM_NUM : ℝ) * (ALPHA_NUM : ℝ)))) *
              lam ^ ((u0 :: us).length + (v0 :: vs).length) *
              alp ^ (countAA (u0 :: us) + countDD (v0 :: vs)) := by linarith
          _ ≤ (gridGet (if lastC then g1 else g0) uw vw : ℝ) *
              lam ^ ((u0 :: us).length + (v0 :: vs).length) *
              alp ^ (countAA (u0 :: us) + countDD (v0 :: vs)) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsum_le (by positivity)) (by positivity)

end Av1324C30aUB
