import ModularTime.GowControl
import ModularTime.GowWronskian

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

def err (s t : ℝ) := residue / (min s t)^8 * |t-s|

namespace Ray
variable (r : Ray h s t a b)

theorem defect_bound {z : ℝ} (p : min s t ≤ z) :
    |r.defect z| ≤ residue/(min s t)^8*h^7 := by
  have m := lt_min r.sp r.tp
  have u := r.hp
  have w := m.trans_le p
  have f : 0 < residue := by unfold residue; norm_num
  rw [defect,abs_div,abs_mul,
    abs_of_pos (by positivity : 0 < residue*(h/z)^8),abs_of_pos u]
  calc
    _ ≤ residue*(h/z)^8 / h := by
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (r.small w)) u.le
    _ = residue/z^8*h^7 := by field_simp
    _ ≤ residue/(min s t)^8*h^7 := by gcongr

include r in
theorem variation {f u : ℝ → ℝ}
    (d : ∀ z, 0 < z → HasDerivAt f (u z*r.defect z) z)
    (ub : ∀ z, |u z| ≤ 1) : |f t-f s| ≤ err s t*h^7 := by
  have m := lt_min r.sp r.tp
  have y (z : ℝ) (p : z ∈ Ici (min s t)) :
      ‖u z*r.defect z‖ ≤ residue/(min s t)^8*h^7 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ub z)).trans (r.defect_bound p)
  have a := (convex_Ici (min s t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z p => (d z (m.trans_le p)).hasDerivWithinAt) y
    (show s ∈ Ici (min s t) from min_le_left s t) (show t ∈ Ici (min s t) from min_le_right s t)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at a
  rw [err,mul_right_comm]
  exact a

include r

theorem one :
    |cos ((t-s)/h)*A (h/t)-sin ((t-s)/h)*B (h/t) - (A (h/s)*a+C (h/s)*b)| ≤
      err s t*h^7 := by
  have w := r.variation (u := fun z => cos ((z-s)/h)) (fun _ => r.dleft)
    (fun _ => abs_cos_le_one _)
  simpa [left,U,V,r.yt,r.vt,r.va,r.ya] using w

theorem two :
    |sin ((t-s)/h)*A (h/t)+cos ((t-s)/h)*B (h/t) - (B (h/s)*a+D (h/s)*b)| ≤
      err s t*h^7 := by
  have w := r.variation (u := fun z => sin ((z-s)/h)) (fun _ => r.dright)
    (fun _ => abs_sin_le_one _)
  simpa [right,U,V,r.yt,r.vt,r.va,r.ya] using w

end Ray
end ModularTime.Gowdy

