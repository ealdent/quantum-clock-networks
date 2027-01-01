import ClockFlow.TiltLaw

/-! Reciprocal squared overlap m between x and Bx. The rough bound
is global. The additive correction in the refined bound will matter
in the exponent of a probability ratio. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}
variable {f : ℝ}

structure Turn (q b r f k c m : ℝ) extends Tilt q b r f where
  scale : k*r=b
  overlap : k*b=c
  inv : c*m=1

theorem Tilt.turn (a : Tilt q b r f) : Turn q b r f (b/r) (b^2/r) (r/b^2) := by
  have o := (eps_pos q).trans_le a.jensen
  have u := (sq_pos_of_pos o).trans_le a.sq
  exact ⟨a,div_mul_cancel₀ _ u.ne',by field_simp,by field_simp⟩

namespace Turn
variable (a : Turn q b r f k c m)
include a

theorem bpos : 0 < b := (eps_pos q).trans_le a.jensen
theorem rpos : 0 < r := (sq_pos_of_pos a.bpos).trans_le a.sq
theorem one : 1 ≤ k := by
  apply le_of_mul_le_mul_right _ a.rpos
  rw [a.scale,one_mul]
  exact a.unit
theorem b_le : b ≤ c := by rw [← a.overlap]; nlinarith [a.one,a.bpos]
theorem cpos : 0 < c := a.bpos.trans_le a.b_le
theorem angle : k^2*r=c := by rw [sq,mul_assoc,a.scale,a.overlap]
theorem unit_c : c ≤ 1 := by
  apply le_of_mul_le_mul_right _ a.rpos
  rw [← a.overlap,mul_right_comm,a.scale,one_mul,← sq]
  exact a.sq
theorem mpos : 0 < m := pos_of_mul_pos_right (a.inv.symm ▸ one_pos) a.cpos.le
theorem growth : m ≤ exp q := by
  apply le_of_mul_le_mul_left _ (eps_pos q)
  rw [recover]
  exact (mul_le_mul_of_nonneg_right (a.jensen.trans a.b_le) a.mpos.le).trans_eq a.inv

theorem square (v : ℝ) : c-4*v*(b-v*r)=r*(k-2*v)^2 := by
  rw [← a.angle,← a.scale]
  ring

theorem rough : m ≤ exp q/4+q+1 := by
  have h := a.coarse
  have i := a.square 1
  have w : 4*eps q ≤ c+4*(q+1)*eps q*c := by
    linarith only [h,i,mul_nonneg a.rpos.le (sq_nonneg (k-2*1)),
      mul_le_mul_of_nonneg_left a.b_le (show 0 ≤ (q+1)*eps q by
        have := a.nonneg; have := eps_pos q; positivity)]
  have g := mul_le_mul_of_nonneg_right w a.mpos.le
  rw [add_mul,a.inv,mul_assoc _ c m,a.inv,mul_one] at g
  apply le_of_mul_le_mul_left _ (eps_pos q)
  linarith only [recover q,g]

theorem refined (e : (q+1)*eps q ≤ 1/16) :
    m ≤ exp q/4+(q+2)/4+(q+2)^2*eps q/2 := by
  have n := a.nonneg
  have w := eps_pos q
  have j : 0 ≤ slope q := by unfold slope; linarith
  have v := mul_le_mul_of_nonneg_left (a.sharp e) j
  have i := a.square (slope q)
  have l : 0 ≤ (q+2)*eps q := by positivity
  have u : (q+2)*eps q ≤ 1/2 := by nlinarith
  have k : 4*eps q*(1-(q+2)*eps q) ≤ c := by
    have z : 1-(q+2)*eps q ≤ slope q*(1-slope q*eps q) := by
      have y : slope q ≤ 1 := by unfold slope; nlinarith
      have t : slope q^2 ≤ 1 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right t w.le,show slope q=1-(q+1)*eps q by rfl]
    linarith only [v,i,mul_nonneg a.rpos.le (sq_nonneg (k-2*slope q)),
      mul_le_mul_of_nonneg_left z w.le]
  apply le_of_mul_le_mul_left _ a.cpos
  rw [a.inv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k (by positivity))
  have y : 1 ≤ (1-(q+2)*eps q)*(1+(q+2)*eps q+2*((q+2)*eps q)^2) := by
    nlinarith [mul_nonneg (sq_nonneg ((q+2)*eps q)) (sub_nonneg.mpr u)]
  linarith only [y,congrArg (fun v => (1-(q+2)*eps q)*v) (recover q)]

end Turn
end ClockFlow.Rare
