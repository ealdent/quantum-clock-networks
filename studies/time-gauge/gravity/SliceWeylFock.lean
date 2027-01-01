import SliceWeylFockNeutral

/-! # Sharp massless wave operators with both physical polarizations -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

variable {a b : Mode → ℂ} (ha : Summable (fun k => ‖a k‖^2))
    (hb : Summable (fun k => ‖b k‖^2)) (ha0 : ∀ i, a (0,i) = 0) (hb0 : ∀ i, b (0,i) = 0)

theorem radiation_form {d : ℂ} (hd : HasSum (fun k => conj (a k)*b k - conj (b k)*a k) d)
    (x y : Core) :
    ⟪embed (radiation a ha ha0 x),embed (radiation b hb hb0 y)⟫_ℂ -
      ⟪embed (radiation b hb hb0 x),embed (radiation a ha ha0 y)⟫_ℂ =
      d * ⟪embed x,embed y⟫_ℂ := by
  rw [radiation_sym ha ha0,radiation_sym hb hb0 x,← inner_sub_right,← map_sub,
    ← Module.End.mul_apply,← Module.End.mul_apply,← LinearMap.sub_apply,
    radiation_comm ha hb ha0 hb0 hd,LinearMap.smul_apply,Module.End.one_apply,
    map_smul,inner_smul_right]

theorem radiation_commute_iff :
    Commute (radiation a ha ha0) (radiation b hb hb0) ↔
      HasSum (fun k => conj (a k) * b k - conj (b k) * a k) 0 := by
  constructor
  · intro hc
    have hs := skew_sum ha hb
    have hd := radiation_form ha hb ha0 hb0 hs ground ground
    rw [radiation_sym ha ha0,radiation_sym hb hb0 ground,← Module.End.mul_apply,
      ← Module.End.mul_apply,hc.eq,sub_self,inner_self_eq_norm_sq_to_K,ground_norm] at hd
    simp only [one_pow,RCLike.ofReal_one,mul_one] at hd
    exact hd.symm ▸ hs
  · intro hd
    apply LinearMap.ext
    intro v
    apply vector_inj
    exact DFunLike.congr_fun ((commute_iff ha hb).mpr hd).eq (vector v)

theorem radiation_commute_iff_real :
    Commute (radiation a ha ha0) (radiation b hb hb0) ↔
      (∑' k, conj (a k) * b k).im = 0 :=
  (radiation_commute_iff ha hb ha0 hb0).trans
    ((commute_iff ha hb).symm.trans (commute_iff_real ha hb))

theorem separate_polarizations (hd : ∀ k, a k = 0 ∨ b k = 0) :
    Commute (field a ha) (field b hb) := by
  rw [commute_iff ha hb]
  refine hasSum_zero.congr_fun fun k => ?_
  rcases hd k with h|h <;> simp [h]

theorem shifted_two_point (r t : ℝ) (x y : X) :
    ⟪j vacuum,j (field (shift r x a) (shift_sum r x ha)
      (field (shift t y b) (shift_sum t y hb) vacuum))⟫_ℂ =
    ∑' k, phase (omega k.1 * (t-r) + angle k.1 (y-x)) * (conj (a k) * b k) := by
  rw [vacuum_two_point]
  refine tsum_congr fun k => ?_
  rw [shift,shift,map_mul,← phase_neg,angle_sub,
    show omega k.1 * (t-r) + (angle k.1 y-angle k.1 x) =
      -(omega k.1*r + angle k.1 x) + (omega k.1*t + angle k.1 y) by ring,
    phase_add (-(omega k.1*r + angle k.1 x)) (omega k.1*t + angle k.1 y)]
  ring

#print axioms radiation_form
#print axioms radiation_commute_iff_real
#print axioms separate_polarizations
#print axioms shifted_two_point
end ADM.Slice.Tidal.Fock
