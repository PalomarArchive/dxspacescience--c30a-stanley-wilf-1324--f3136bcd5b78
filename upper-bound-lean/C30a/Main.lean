module

public import C30a.Defs
public import C30a.DominoEnum
public import C30a.GreedyColoring
public import C30a.IsolatedDomino
public import C30a.Supermartingale
public import C30a.CertData0
public import C30a.CertData1
public import C30a.CertVerify0
public import C30a.CertVerify1
public import C30a.CertVerify2
public import C30a.CertVerify3
public import C30a.CertVerify4
public import C30a.CertVerify5
public import C30a.CertVerify6
public import C30a.CertVerify7

@[expose] public section

namespace Av1324C30aUB

theorem cert_all_ok (lc : Bool) (uw vw : ℕ) (hu : uw < 64) (hv : vw < 64) :
    checkState grid0 grid1 lc uw vw = true := by
  cases lc
  · by_cases h16 : uw < 16
    · exact cert_shard0_ok uw vw (by omega) h16 hv
    · by_cases h32 : uw < 32
      · exact cert_shard1_ok uw vw (by omega) h32 hv
      · by_cases h48 : uw < 48
        · exact cert_shard2_ok uw vw (by omega) h48 hv
        · exact cert_shard3_ok uw vw (by omega) hu hv
  · by_cases h16 : uw < 16
    · exact cert_shard4_ok uw vw (by omega) h16 hv
    · by_cases h32 : uw < 32
      · exact cert_shard5_ok uw vw (by omega) h32 hv
      · by_cases h48 : uw < 48
        · exact cert_shard6_ok uw vw (by omega) h48 hv
        · exact cert_shard7_ok uw vw (by omega) hu hv

theorem grid0_le_max (uw vw : ℕ) (hu : uw < 64) (hv : vw < 64) :
    gridGet grid0 uw vw ≤ 1000000000 := by
  have h := cert_all_ok false uw vw hu hv
  simp only [checkState, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem main_theorem : TargetStatement := by
  refine ⟨(1170 : ℝ), by norm_num, fun n => ?_⟩
  set lam : ℝ := (LAM_NUM : ℝ) / (LAM_DEN : ℝ)
  set alp : ℝ := (ALPHA_NUM : ℝ) / (ALPHA_DEN : ℝ)
  have hsc_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by unfold CERT_SCALE; positivity
  have halp_ge1 : 1 ≤ alp := by unfold alp ALPHA_NUM ALPHA_DEN; norm_num
  have h1 : (Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } : ℝ) ≤
      ∑ D : Domino n, (noCBCount false (redWord D) (blueWord D) : ℝ) := by
    exact_mod_cast card_av1324_le_sum_domino n
  have h2 : ∑ D : Domino n, (noCBCount false (redWord D) (blueWord D) : ℝ) ≤
      (1170 : ℝ) * lam ^ n * ∑ D : Domino n, alp ^ (isoSet D).card := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro D _
    have hlen : (redWord D).length + (blueWord D).length = n := by
      rw [redWord_length, blueWord_length]
      have := D.1.2.isLt; omega
    have hsm := supermartingale_bound cert_all_ok n false (redWord D) (blueWord D) (le_of_eq hlen)
    simp only [Bool.false_eq_true, ↓reduceIte, hlen] at hsm
    have hp_le : (gridGet grid0 (win6 false (redWord D)) (win6 true (blueWord D)) : ℝ) ≤ (1000000000 : ℝ) := by
      exact_mod_cast grid0_le_max _ _ (win6_lt_64 _ _) (win6_lt_64 _ _)
    have hiso : alp ^ (countAA (redWord D) + countDD (blueWord D)) ≤ alp * alp ^ (isoSet D).card := by
      have hpow_le : alp ^ (countAA (redWord D) + countDD (blueWord D)) ≤ alp ^ ((isoSet D).card + 1) :=
        pow_le_pow_right₀ halp_ge1 (countAA_add_countDD_le_iso D)
      rw [pow_succ, mul_comm] at hpow_le
      exact hpow_le
    have hmul : (noCBCount false (redWord D) (blueWord D) : ℝ) * (CERT_SCALE : ℝ) ≤
        (1000000000 : ℝ) * lam ^ n * (alp * alp ^ (isoSet D).card) := by
      calc (noCBCount false (redWord D) (blueWord D) : ℝ) * (CERT_SCALE : ℝ)
          ≤ (gridGet grid0 (win6 false (redWord D)) (win6 true (blueWord D)) : ℝ) * lam ^ n *
              alp ^ (countAA (redWord D) + countDD (blueWord D)) := hsm
        _ ≤ (1000000000 : ℝ) * lam ^ n * (alp * alp ^ (isoSet D).card) := by
            have hA : (gridGet grid0 (win6 false (redWord D)) (win6 true (blueWord D)) : ℝ) * lam ^ n ≤
                (1000000000 : ℝ) * lam ^ n := mul_le_mul_of_nonneg_right hp_le (by positivity)
            exact mul_le_mul hA hiso (by positivity) (by positivity)
    have hdiv : (noCBCount false (redWord D) (blueWord D) : ℝ) ≤
        ((1000000000 : ℝ) / (CERT_SCALE : ℝ) * alp) * lam ^ n * alp ^ (isoSet D).card := by
      rw [← le_div_iff₀ hsc_pos] at hmul
      have hrhs : (1000000000 : ℝ) * lam ^ n * (alp * alp ^ (isoSet D).card) / (CERT_SCALE : ℝ) =
          ((1000000000 : ℝ) / (CERT_SCALE : ℝ) * alp) * lam ^ n * alp ^ (isoSet D).card := by ring
      linarith
    have hc1170 : (1000000000 : ℝ) / (CERT_SCALE : ℝ) * alp = (1170 : ℝ) := by
      unfold CERT_SCALE alp ALPHA_NUM ALPHA_DEN; norm_num
    rw [hc1170] at hdiv
    exact hdiv
  have h3 : ∑ D : Domino n, alp ^ (isoSet D).card ≤ ((709 : ℝ) / 100) ^ n :=
    sum_domino_alpha_iso_le card_domino_exact n
  have hprod : lam * ((709 : ℝ) / 100) = (1027341 : ℝ) / 78125 := by
    unfold lam LAM_NUM LAM_DEN; norm_num
  calc (Fintype.card { σ : Equiv.Perm (Fin n) // Avoids1324 σ } : ℝ)
      ≤ (1170 : ℝ) * lam ^ n * ∑ D : Domino n, alp ^ (isoSet D).card := le_trans h1 h2
    _ ≤ (1170 : ℝ) * lam ^ n * ((709 : ℝ) / 100) ^ n := by
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1170 : ℝ) * (lam * ((709 : ℝ) / 100)) ^ n := by rw [mul_pow]; ring
    _ = (1170 : ℝ) * ((1027341 : ℝ) / 78125) ^ n := by rw [hprod]

end Av1324C30aUB
