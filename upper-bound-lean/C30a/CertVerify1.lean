module

public import C30a.Defs
public import C30a.Supermartingale
public import C30a.CertData0
public import C30a.CertData1
public import Mathlib.Tactic.IntervalCases
import C30a.DominoEnum

@[expose] public section

namespace Av1324C30aUB

theorem chk_s1_r16 : checkRow grid0 grid1 false 16 = true := by decide

theorem chk_s1_r17 : checkRow grid0 grid1 false 17 = true := by decide

theorem chk_s1_r18 : checkRow grid0 grid1 false 18 = true := by decide

theorem chk_s1_r19 : checkRow grid0 grid1 false 19 = true := by decide

theorem chk_s1_r20 : checkRow grid0 grid1 false 20 = true := by decide

theorem chk_s1_r21 : checkRow grid0 grid1 false 21 = true := by decide

theorem chk_s1_r22 : checkRow grid0 grid1 false 22 = true := by decide

theorem chk_s1_r23 : checkRow grid0 grid1 false 23 = true := by decide

theorem chk_s1_r24 : checkRow grid0 grid1 false 24 = true := by decide

theorem chk_s1_r25 : checkRow grid0 grid1 false 25 = true := by decide

theorem chk_s1_r26 : checkRow grid0 grid1 false 26 = true := by decide

theorem chk_s1_r27 : checkRow grid0 grid1 false 27 = true := by decide

theorem chk_s1_r28 : checkRow grid0 grid1 false 28 = true := by decide

theorem chk_s1_r29 : checkRow grid0 grid1 false 29 = true := by decide

theorem chk_s1_r30 : checkRow grid0 grid1 false 30 = true := by decide

theorem chk_s1_r31 : checkRow grid0 grid1 false 31 = true := by decide

theorem cert_shard1_ok (uw vw : ℕ) (hu1 : 16 ≤ uw) (hu2 : uw < 32) (hv : vw < 64) :
    checkState grid0 grid1 false uw vw = true := by
  have hrow : checkRow grid0 grid1 false uw = true := by
    interval_cases uw
    · exact chk_s1_r16
    · exact chk_s1_r17
    · exact chk_s1_r18
    · exact chk_s1_r19
    · exact chk_s1_r20
    · exact chk_s1_r21
    · exact chk_s1_r22
    · exact chk_s1_r23
    · exact chk_s1_r24
    · exact chk_s1_r25
    · exact chk_s1_r26
    · exact chk_s1_r27
    · exact chk_s1_r28
    · exact chk_s1_r29
    · exact chk_s1_r30
    · exact chk_s1_r31
  exact List.all_eq_true.mp hrow vw (List.mem_range.mpr hv)

end Av1324C30aUB
