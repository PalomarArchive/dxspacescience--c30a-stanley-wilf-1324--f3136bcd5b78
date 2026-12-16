module

public import C30a.Defs
public import C30a.Supermartingale
public import C30a.CertData0
public import C30a.CertData1
public import Mathlib.Tactic.IntervalCases
import C30a.CertVerify3

@[expose] public section

namespace Av1324C30aUB

theorem chk_s6_r32 : checkRow grid0 grid1 true 32 = true := by decide

theorem chk_s6_r33 : checkRow grid0 grid1 true 33 = true := by decide

theorem chk_s6_r34 : checkRow grid0 grid1 true 34 = true := by decide

theorem chk_s6_r35 : checkRow grid0 grid1 true 35 = true := by decide

theorem chk_s6_r36 : checkRow grid0 grid1 true 36 = true := by decide

theorem chk_s6_r37 : checkRow grid0 grid1 true 37 = true := by decide

theorem chk_s6_r38 : checkRow grid0 grid1 true 38 = true := by decide

theorem chk_s6_r39 : checkRow grid0 grid1 true 39 = true := by decide

theorem chk_s6_r40 : checkRow grid0 grid1 true 40 = true := by decide

theorem chk_s6_r41 : checkRow grid0 grid1 true 41 = true := by decide

theorem chk_s6_r42 : checkRow grid0 grid1 true 42 = true := by decide

theorem chk_s6_r43 : checkRow grid0 grid1 true 43 = true := by decide

theorem chk_s6_r44 : checkRow grid0 grid1 true 44 = true := by decide

theorem chk_s6_r45 : checkRow grid0 grid1 true 45 = true := by decide

theorem chk_s6_r46 : checkRow grid0 grid1 true 46 = true := by decide

theorem chk_s6_r47 : checkRow grid0 grid1 true 47 = true := by decide

theorem cert_shard6_ok (uw vw : ℕ) (hu1 : 32 ≤ uw) (hu2 : uw < 48) (hv : vw < 64) :
    checkState grid0 grid1 true uw vw = true := by
  have hrow : checkRow grid0 grid1 true uw = true := by
    interval_cases uw
    · exact chk_s6_r32
    · exact chk_s6_r33
    · exact chk_s6_r34
    · exact chk_s6_r35
    · exact chk_s6_r36
    · exact chk_s6_r37
    · exact chk_s6_r38
    · exact chk_s6_r39
    · exact chk_s6_r40
    · exact chk_s6_r41
    · exact chk_s6_r42
    · exact chk_s6_r43
    · exact chk_s6_r44
    · exact chk_s6_r45
    · exact chk_s6_r46
    · exact chk_s6_r47
  exact List.all_eq_true.mp hrow vw (List.mem_range.mpr hv)

end Av1324C30aUB
