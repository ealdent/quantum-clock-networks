import Formal.ClockInterveneRoute

/-! Equality in the single-clock bound with all outcomes retained.
An unused clock result gives the same score as no intervention. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

theorem best_size : size best = 1 := by
  have t := (spread.iso ((correct hands.1 false).op (branch K false ground))).trans
    ((correct hands.1 false).iso _)
  rw [optimal_packet,scale_mass,half_norm,encoded_norm,read_weight hands.1] at t
  linarith

theorem best_contrast : contrast best = Real.sqrt 2/2 := by
  have r (a b : Bool) :
      best a b = ((((Real.sqrt 2/2)/2 +
        ((if a then -1 else 1) + (if b then -1 else 1))/4 : ℝ)) : ℂ) := by
    cases a <;> cases b <;> simp [best,halfRoot,sign]
  rw [contrast,r,r,normSq_ofReal,normSq_ofReal]
  norm_num
  ring

theorem scale_born (z : ℂ) (g : Vector) (F : Kernel) :
    (born (dm (z • g)) F).re = normSq z * (born (dm g) F).re := by
  have h : born (dm (z • g)) F = (normSq z : ℂ) * born (dm g) F := by
    simp only [born,dm,← Complex.mul_conj,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,map_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

/-- Normalization is derived from the gates. The bound covers all
other conserving outcome-dependent operations as well. -/
theorem one_optimum (i j : Bool) :
    (∑ b, StillGround.mass ((afterRead i j b).op (branch K b ground))) = 1 ∧
    (∑ b, (born (dm ((afterRead i j b).op (branch K b ground))) (accept i j)).re) =
      oneCeiling := by
  constructor
  · simp_rw [Gate.iso, read_weight hands.1]
    norm_num
  simp_rw [implemented,scale_born,half_norm,physical_rate _ _ best best_size,best_contrast]
  simp [oneCeiling]
  ring

theorem free_probability (i j : Bool) :
    (born (dm ((buttons i j).op ground)) (accept i j)).re = 1/2 := by
  have a := (buttons i j).conserve ground
  rw [ground_energy,map_zero] at a
  have h := eigen_stationary (f := (buttons i j).op ground) (E := 0) (by simp [a])
  rw [stationary_half h (dm_trace (((buttons i j).iso _).trans ground_mass))]
  norm_num

/-- The same read without feeding its result to any subsequent gate.
The later commuting unitary may still depend on the fresh questions. -/
theorem no_feedback (T : Gate) (i j : Bool) :
    (∑ b, (born (dm (T.op (branch K b ground))) (accept i j)).re) = 1/2 := by
  let g := T.op ground
  let f := T.op (dial K ground)
  have a : device g = 0 := by rw [show g = _ from rfl, T.conserve,ground_energy,map_zero]
  have b : device f = f := by
    unfold f
    rw [T.conserve,dial_energy ground_energy hands.1]
  have u : Stationary (dm g) := eigen_stationary (E := 0) (by simp [a])
  have v : Stationary (dm f) := eigen_stationary (E := 1) (by simp [b])
  have m : normalized (dm g) := dm_trace ((T.iso ground).trans ground_mass)
  have n : normalized (dm f) := dm_trace (by rw [T.iso,dial_mass,ground_mass])
  have c (x y : Bits) :
      dm (T.op (branch K true ground)) x y + dm (T.op (branch K false ground)) x y =
        (dm g x y + dm f x y)/2 := by
    simp only [split_read,map_add,map_smul,dm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      show sign true = -1 by rfl,show sign false = 1 by rfl,
      map_add,map_mul,map_div₀,map_neg,map_one,map_ofNat,g,f]
    ring
  have t : born (dm (T.op (branch K true ground))) (accept i j) +
      born (dm (T.op (branch K false ground))) (accept i j) =
      (born (dm g) (accept i j) + born (dm f) (accept i j))/2 := by
    simp only [born,← sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← add_mul,c]
    ring
  rw [stationary_half u m,stationary_half v n] at t
  rw [Fintype.sum_bool, ← add_re, t]
  norm_num

end ClockNetwork.Intervene.Relay
