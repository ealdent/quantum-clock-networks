import Frontiers.path_capacity.extensions.ContinuousEquality
import Frontiers.path_capacity.extensions.SphereBetween

/-! For a budget strictly below π/2, equality forces the unobserved
states to be pure too. At π/2 the intervening states can be mixed. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section
namespace Source
variable (R : Source Interval 2) {L : ℝ}

theorem lift_dot (x y : Interval) :
    ⟪lift (R.state x),lift (R.state y)⟫ = cos (2*turn (R.state x) (R.state y)) :=
  (doubled (R.sample ![x,y]) 0 1).symm

theorem saturate (h : R.budget L)
    (k : turn (R.state start) (R.state finish) = L) (x : Interval) :
    turn (R.state start) (R.state x) + turn (R.state x) (R.state finish) = L := by
  have b := turn_triangle (R.ps start) (R.ps x) (R.ps finish)
    (R.tr start) (R.tr x) (R.tr finish)
  refine le_antisymm ?_ (k.ge.trans b)
  rcases (show start ≤ x from x.property.1).eq_or_lt with a|a
  · rw [← a,turn_self (R.ps _) (R.tr _),zero_add,k]
  rcases (show x ≤ finish from x.property.2).eq_or_lt with c|c
  · rw [c,turn_self (R.ps _) (R.tr _),add_zero,k]
  exact R.split h start x finish a c

theorem forced_arc (h : R.budget L)
    (k : turn (R.state start) (R.state finish) = L) (x : Interval) :
    sin (2*L) • lift (R.state x) =
      sin (2*turn (R.state x) (R.state finish)) • lift (R.state start) +
      sin (2*turn (R.state start) (R.state x)) • lift (R.state finish) := by
  have r := R.lift_dot start finish
  rw [k,← R.saturate h k x,mul_add] at r
  have q := R.lift_dot finish x
  rw [show turn (R.state finish) (R.state x) = turn (R.state x) (R.state finish)
    by rw [turn,turn,root_symm]] at q
  have u (z) := unit_lift (R.ps z) (R.tr z)
  rw [← R.saturate h k x,mul_add]
  exact PathSphere.between (u start) (u x) (u finish) (R.lift_dot start x) q r

theorem all_pure (μ : Measure Interval) [IsProbabilityMeasure μ] (h : R.budget L)
    (lo : 0 < L) (hi : L < π/2) (e : R.information μ = pairInfo (cos L)) (x : Interval) :
    (R.state x).det = 0 := by
  obtain ⟨a,b,k,_⟩ := (R.optimal_iff μ h lo hi.le).mp e
  have w := congrArg (fun z : PathQubit.Space => z 3) (R.forced_arc h k x)
  change sin (2*L) * height (R.state x) =
    sin _ * height (R.state start) + sin _ * height (R.state finish) at w
  have m : height (R.state x) = 0 := by
    apply (mul_eq_zero.mp (show sin (2*L) * height (R.state x) = 0 by
      rw [w];simp [height,a,b])).resolve_left
    exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have t := height_sq (R.ps x)
  exact Complex.ext (by rw [Complex.zero_re];linarith [show height (R.state x)^2 = 0 by rw [m];ring])
    (Complex.nonneg_iff.mp (R.ps x).det_nonneg).2.symm

end Source

theorem mixed_middle :
    ∃ R : Source Interval 2, R.budget (π/2) ∧
      R.information balanced = pairInfo (cos (π/2)) ∧ R.entropy middle = log 2 := by
  let A : Tilt := ⟨π/2,by linarith [pi_pos],le_rfl,0,1,zero_le_one,by norm_num⟩
  refine ⟨A.path,A.fits,?_,?_⟩
  · rw [A.information,← endpoint (by linarith [pi_pos]) le_rfl]
    change ent (1 - cos (π/2)^2+(1 * cos (π/2))^2) - ent ((1 * cos (π/2))^2) = _
    simp [cos_pi_div_two,ent_zero]
  rw [Source.entropy,state_entropy (A.path.ps _) (A.path.tr _),A.altitude]
  have c : A.a middle = 0 := by norm_num [Tilt.a,middle]
  rw [c,cos_zero,show A.h = 1 from rfl,one_mul,one_pow]
  simp [ent,rad,binEntropy_two_inv]

end
end PathMoments
