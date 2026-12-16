module

public import C30a.Defs
public import C30a.Supermartingale
public import C30a.CertData0
public import C30a.CertData1
public import Mathlib.Tactic.IntervalCases
import C30a.CertVerify1

@[expose] public section

namespace Av1324C30aUB

theorem chk_s3_r48 : checkRow grid0 grid1 false 48 = true := by decide

theorem chk_s3_r49 : checkRow grid0 grid1 false 49 = true := by decide

theorem chk_s3_r50 : checkRow grid0 grid1 false 50 = true := by decide

theorem chk_s3_r51 : checkRow grid0 grid1 false 51 = true := by decide

theorem chk_s3_r52 : checkRow grid0 grid1 false 52 = true := by decide

theorem chk_s3_r53 : checkRow grid0 grid1 false 53 = true := by decide

theorem chk_s3_r54 : checkRow grid0 grid1 false 54 = true := by decide

theorem chk_s3_r55 : checkRow grid0 grid1 false 55 = true := by decide

theorem chk_s3_r56 : checkRow grid0 grid1 false 56 = true := by decide

theorem chk_s3_r57 : checkRow grid0 grid1 false 57 = true := by decide

theorem chk_s3_r58 : checkRow grid0 grid1 false 58 = true := by decide

theorem chk_s3_r59 : checkRow grid0 grid1 false 59 = true := by decide

theorem chk_s3_r60 : checkRow grid0 grid1 false 60 = true := by decide

theorem chk_s3_r61 : checkRow grid0 grid1 false 61 = true := by decide

theorem chk_s3_r62 : checkRow grid0 grid1 false 62 = true := by decide

theorem chk_s3_r63 : checkRow grid0 grid1 false 63 = true := by decide

theorem cert_shard3_ok (uw vw : ℕ) (hu1 : 48 ≤ uw) (hu2 : uw < 64) (hv : vw < 64) :
    checkState grid0 grid1 false uw vw = true := by
  have hrow : checkRow grid0 grid1 false uw = true := by
    interval_cases uw
    · exact chk_s3_r48
    · exact chk_s3_r49
    · exact chk_s3_r50
    · exact chk_s3_r51
    · exact chk_s3_r52
    · exact chk_s3_r53
    · exact chk_s3_r54
    · exact chk_s3_r55
    · exact chk_s3_r56
    · exact chk_s3_r57
    · exact chk_s3_r58
    · exact chk_s3_r59
    · exact chk_s3_r60
    · exact chk_s3_r61
    · exact chk_s3_r62
    · exact chk_s3_r63
  exact List.all_eq_true.mp hrow vw (List.mem_range.mpr hv)

end Av1324C30aUB
