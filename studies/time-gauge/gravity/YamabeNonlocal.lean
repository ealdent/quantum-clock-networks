import YamabeRicci
import YamabeAlias

/-! Genuine failure of germ locality at the flat datum. A product of
periodic coordinate stretches, followed by a constant conformal change,
can match δ on an open set and shift the clock there. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (SameNear Germwise conformal conformal_q)

namespace Stretch
variable {s : ℝ} (hs : 0 < s) (h : ∀ i, Positive (factor s i))

def shrink (s : ℝ) : R := ((1+s)^2)⁻¹ • (1:R)

theorem shrink_pos (hs : 0 < s) : Positive (shrink s) := by
  intro x
  rw [shrink,map_smul,smul_eq_mul,map_one]
  positivity

def nearby (hs : 0 < s) (h : ∀ i, Positive (factor s i)) : Q :=
  conformal (sample h) (shrink_pos hs)

theorem nearby_matches : SameNear 0 (nearby hs h).val (flat 0).val := by
  intro j
  rcases j with _ | ⟨i,j⟩
  · exact Eventually.of_forall (fun _ => rfl)
  change ∀ᶠ y in 𝓝 (0:Point), eval y (shrink s * diagonal s i j) = eval y (delta i j)
  filter_upwards [local_factor s i] with y hy
  by_cases e : i = j
  · rw [delta,if_pos e,diagonal,if_pos e,map_mul,shrink,map_smul,smul_eq_mul,map_one,
      mul_one,map_pow,hy,inv_mul_cancel₀ (by positivity)]
  rw [delta,if_neg e,diagonal,if_neg e,mul_zero]

theorem nearby_admits : Admits (nearby hs h) :=
  (related_scale (shrink_pos hs) (conformal_q (sample h) _)).admits (sample_unit h).admits

theorem nearby_reference : 1 < eval 0 (reference (nearby hs h)) := by
  rw [nearby,reference_shape (sample_unit h).admits (shrink_pos hs) (conformal_q _ _),
    reference_eq (sample_unit h) (Related.refl _)]
  have e := congrArg (eval 0) (ShapeTime.sigma_square (sample h))
  rw [map_pow,sample_v,map_mul,map_mul,(local_factor s 0).self_of_nhds,
    (local_factor s 1).self_of_nhds,(local_factor s 2).self_of_nhds] at e
  nlinarith [ShapeTime.sigma_pos (sample h) 0,pow_pos hs 3,sq_nonneg s]

theorem nearby_clock (r : ℝ) :
    eval 0 (clock r (nearby hs h)) = -(3/(2*r))*Real.log (1+s) := by
  rw [nearby,clock_shape r (sample_unit h).admits (shrink_pos hs) (conformal_q _ _),
    clock_zero (sample_unit h),zero_add,map_smul,smul_eq_mul,ShapeTime.log_eval (shrink_pos hs),
    shrink,map_smul,smul_eq_mul,map_one,mul_one,Real.log_inv,Real.log_pow]
  push_cast
  ring

end Stretch

theorem reference_nonlocal : ¬ Germwise Admits reference := by
  intro h
  obtain ⟨_,hs,hp⟩ := Stretch.small
  have e := h _ _ _ (Stretch.nearby_admits hs hp) (flat_admits 0) (Stretch.nearby_matches hs hp)
  rw [flat_reference,map_one] at e
  exact (Stretch.nearby_reference hs hp).ne e.symm

theorem clock_nonlocal {r : ℝ} (hr : r ≠ 0) : ¬ Germwise Admits (clock r) := by
  intro h
  obtain ⟨s,hs,hp⟩ := Stretch.small
  have e := h _ _ _ (Stretch.nearby_admits hs hp) (flat_admits 0) (Stretch.nearby_matches hs hp)
  rw [flat_clock,map_zero,Stretch.nearby_clock] at e
  exact (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hr)))
    (Real.log_pos (by linarith : 1 < 1+s)).ne') e

#print axioms Stretch.nearby_matches
#print axioms Stretch.nearby_clock
#print axioms reference_nonlocal
#print axioms clock_nonlocal
end ADM.Quantum.Yamabe
