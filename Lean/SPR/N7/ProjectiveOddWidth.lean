import SPR.N7.OddWidthHermite
import SPR.N7.ProjectiveHermite

/-!
# Projective comparison for the ordinary odd width

The coefficient product forced by the Hermite differences in the
projective coordinate compares two quotients of the original ordinary
width. Antitonicity beyond the two contacts transfers the comparison
from the last contact to an earlier source root.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- With `b < u < v < z ≤ w`, a strict projective coefficient product
at `u` and `v` implies a strict increase of the original width price
between `b` and `z`. -/
theorem oddWidth_projective_price {K : Box 7} {b u v z w : ℝ}
    (hb : 0 ≤ b) (hbu : b < u) (huv : u < v) (hvz : v < z) (hzw : z ≤ w)
    (hprice : (oddWidth K).eval b <
      (oddWidth K).eval w * ((u - b) / (w - u)) * ((v - b) / (w - v))) :
    (oddWidth K).eval b / ((u - b) * (v - b)) < (oddWidth K).eval z / ((z - u) * (z - v)) := by
  have huw := huv.trans (hvz.trans_le hzw)
  have hvw := hvz.trans_le hzw
  have hgap_b := mul_pos (sub_pos.mpr hbu) (sub_pos.mpr (hbu.trans huv))
  have hgap_w := mul_pos (sub_pos.mpr huw) (sub_pos.mpr hvw)
  have heq : (oddWidth K).eval w * ((u - b) / (w - u)) * ((v - b) / (w - v)) =
      (oddWidth K).eval w / ((w - u) * (w - v)) * ((u - b) * (v - b)) := by
    field_simp [hgap_w.ne', (sub_pos.mpr huw).ne', (sub_pos.mpr hvw).ne']
  rw [heq] at hprice
  exact ((div_lt_iff₀ hgap_b).mpr hprice).trans_le
    (oddWidth_late_ratio_antitone K (hb.trans hbu.le) (hb.trans (hbu.trans huv).le)
      (huv.trans hvz) hvz hzw)

end SPR.N7
