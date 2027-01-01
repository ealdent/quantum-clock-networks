import GowdyVolumeUVTwoStep

/-! # Exact two-slice kick at a fixed detector strength

The sum of the relayed spinor coordinates determines the transported
quadrature. The preserved indefinite pairing recovers each coordinate of
the returned label, including its phase, without a transversality condition. -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open scoped ComplexConjugate
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

def newFront (w a b h : ℝ) : ℂ :=
  front w a b + Complex.I * (h:ℂ)/2 * (back w a b - front w a b)

def newBack (w a b h : ℝ) : ℂ :=
  back w a b + Complex.I * (h:ℂ)/2 * (back w a b - front w a b)

theorem newFront_sub (w a b h : ℝ) :
    newFront w a b h - newBack w a b h = front w a b - back w a b := by
  rw [newFront, newBack, add_sub_add_right_eq_sub]

theorem relay_sum (w a b h : ℝ) (x : ℂ × ℂ) :
    (relay w a b h x).1 + (relay w a b h x).2 =
      newFront w a b h * x.1 + newBack w a b h * x.2 := by
  rw [relay, transport_sum]
  simp only [kick, newFront, newBack]
  ring

/-- Pairing the returned label against any input column tests the kick
through the transported sum of that column. -/
theorem relay_kick_pairing (w a b h r : ℝ) (z y : ℂ × ℂ)
    (hy : relay w a b h y = kick r (relay w a b h z)) (x : ℂ × ℂ) :
    conj x.1 * y.1 - conj x.2 * y.2 =
      conj x.1 * z.1 - conj x.2 * z.2 -
        Complex.I * (r:ℂ)/2 * (newFront w a b h * z.1 + newBack w a b h * z.2) *
          conj (newFront w a b h * x.1 + newBack w a b h * x.2) := by
  rw [← relay_pairing w a b h x y, ← relay_pairing w a b h x z, hy,
    ← relay_sum w a b h z, ← relay_sum w a b h x]
  simp only [kick, map_add]
  ring

theorem twoStep_ray (w a b h r : ℝ) (z : Labels) :
    ∃ y : Labels, twoStep w a b h r (ray z) = ray y ∧
      y.val.1 = z.val.1 - Complex.I * (r:ℂ)/2 *
        (newFront w a b h * z.val.1 + newBack w a b h * z.val.2) * conj (newFront w a b h) ∧
      y.val.2 = z.val.2 + Complex.I * (r:ℂ)/2 *
        (newFront w a b h * z.val.1 + newBack w a b h * z.val.2) * conj (newBack w a b h) := by
  let y := kickLabel (-h) (labelStep w b a (kickLabel r (labelStep w a b (kickLabel h z))))
  have hy : relay w a b h y.val = kick r (relay w a b h z.val) := by
    simp only [y, relay, kickLabel_val, labelStep_val, kick_add, add_neg_cancel,
      kick_zero, transport_rev]
  refine ⟨y, ?_, ?_, ?_⟩
  · simp only [twoStep, LinearIsometryEquiv.trans_apply, push_ray, localOp_ray, y]
  · simpa only [map_one, map_zero, one_mul, zero_mul, sub_zero, mul_one, mul_zero, add_zero]
      using relay_kick_pairing w a b h r z.val y.val hy (1,0)
  · have hp := relay_kick_pairing w a b h r z.val y.val hy (0,1)
    simp only [map_one, map_zero, one_mul, zero_mul, zero_sub, mul_one, mul_zero, zero_add] at hp
    linear_combination -hp

#print axioms newFront
#print axioms newBack
#print axioms newFront_sub
#print axioms relay_sum
#print axioms relay_kick_pairing
#print axioms twoStep_ray

end ADM.Gowdy.VolumeUV.Rigidity
