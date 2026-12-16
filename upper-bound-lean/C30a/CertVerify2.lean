module

public import C30a.Defs
public import C30a.Supermartingale
public import C30a.CertData0
public import C30a.CertData1
public import Mathlib.Tactic.IntervalCases
import C30a.IsolatedDomino

@[expose] public section

namespace Av1324C30aUB

theorem chk_s2_r32 : checkRow grid0 grid1 false 32 = true := by decide

theorem chk_s2_r33 : checkRow grid0 grid1 false 33 = true := by decide

theorem chk_s2_r34 : checkRow grid0 grid1 false 34 = true := by decide

theorem chk_s2_r35 : checkRow grid0 grid1 false 35 = true := by decide

theorem chk_s2_r36 : checkRow grid0 grid1 false 36 = true := by decide

theorem chk_s2_r37 : checkRow grid0 grid1 false 37 = true := by decide

theorem chk_s2_r38 : checkRow grid0 grid1 false 38 = true := by decide

theorem chk_s2_r39 : checkRow grid0 grid1 false 39 = true := by decide

theorem chk_s2_r40 : checkRow grid0 grid1 false 40 = true := by decide

theorem chk_s2_r41 : checkRow grid0 grid1 false 41 = true := by decide

theorem chk_s2_r42 : checkRow grid0 grid1 false 42 = true := by decide

theorem chk_s2_r43 : checkRow grid0 grid1 false 43 = true := by decide

theorem chk_s2_r44 : checkRow grid0 grid1 false 44 = true := by decide

theorem chk_s2_r45 : checkRow grid0 grid1 false 45 = true := by decide

theorem chk_s2_r46 : checkRow grid0 grid1 false 46 = true := by decide

theorem chk_s2_r47 : checkRow grid0 grid1 false 47 = true := by decide

theorem cert_shard2_ok (uw vw : ℕ) (hu1 : 32 ≤ uw) (hu2 : uw < 48) (hv : vw < 64) :
    checkState grid0 grid1 false uw vw = true := by
  have hrow : checkRow grid0 grid1 false uw = true := by
    interval_cases uw
    · exact chk_s2_r32
    · exact chk_s2_r33
    · exact chk_s2_r34
    · exact chk_s2_r35
    · exact chk_s2_r36
    · exact chk_s2_r37
    · exact chk_s2_r38
    · exact chk_s2_r39
    · exact chk_s2_r40
    · exact chk_s2_r41
    · exact chk_s2_r42
    · exact chk_s2_r43
    · exact chk_s2_r44
    · exact chk_s2_r45
    · exact chk_s2_r46
    · exact chk_s2_r47
  exact List.all_eq_true.mp hrow vw (List.mem_range.mpr hv)

end Av1324C30aUB
