module

public import C30a.Defs
public import C30a.Supermartingale
public import C30a.CertData0
public import C30a.CertData1
public import Mathlib.Tactic.IntervalCases
import C30a.CertVerify7

@[expose] public section

namespace Av1324C30aUB

theorem chk_s4_r0 : checkRow grid0 grid1 true 0 = true := by decide

theorem chk_s4_r1 : checkRow grid0 grid1 true 1 = true := by decide

theorem chk_s4_r2 : checkRow grid0 grid1 true 2 = true := by decide

theorem chk_s4_r3 : checkRow grid0 grid1 true 3 = true := by decide

theorem chk_s4_r4 : checkRow grid0 grid1 true 4 = true := by decide

theorem chk_s4_r5 : checkRow grid0 grid1 true 5 = true := by decide

theorem chk_s4_r6 : checkRow grid0 grid1 true 6 = true := by decide

theorem chk_s4_r7 : checkRow grid0 grid1 true 7 = true := by decide

theorem chk_s4_r8 : checkRow grid0 grid1 true 8 = true := by decide

theorem chk_s4_r9 : checkRow grid0 grid1 true 9 = true := by decide

theorem chk_s4_r10 : checkRow grid0 grid1 true 10 = true := by decide

theorem chk_s4_r11 : checkRow grid0 grid1 true 11 = true := by decide

theorem chk_s4_r12 : checkRow grid0 grid1 true 12 = true := by decide

theorem chk_s4_r13 : checkRow grid0 grid1 true 13 = true := by decide

theorem chk_s4_r14 : checkRow grid0 grid1 true 14 = true := by decide

theorem chk_s4_r15 : checkRow grid0 grid1 true 15 = true := by decide

theorem cert_shard4_ok (uw vw : ℕ) (hu1 : 0 ≤ uw) (hu2 : uw < 16) (hv : vw < 64) :
    checkState grid0 grid1 true uw vw = true := by
  have hrow : checkRow grid0 grid1 true uw = true := by
    interval_cases uw
    · exact chk_s4_r0
    · exact chk_s4_r1
    · exact chk_s4_r2
    · exact chk_s4_r3
    · exact chk_s4_r4
    · exact chk_s4_r5
    · exact chk_s4_r6
    · exact chk_s4_r7
    · exact chk_s4_r8
    · exact chk_s4_r9
    · exact chk_s4_r10
    · exact chk_s4_r11
    · exact chk_s4_r12
    · exact chk_s4_r13
    · exact chk_s4_r14
    · exact chk_s4_r15
  exact List.all_eq_true.mp hrow vw (List.mem_range.mpr hv)

end Av1324C30aUB
