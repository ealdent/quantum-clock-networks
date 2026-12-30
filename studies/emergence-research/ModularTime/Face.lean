import ModularTime.GlobalPhase
import ModularTime.NearTurn

/-! Comparing a single phase vector to a true column bounds every
winding residual relative to the reference port. -/
namespace ModularTime.Traces
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {J : Type*} [Fintype J] {d : ℕ} {T S : J → ℝ} {o : J}
  {F : Dates.Sites d → ℝ} {B : Projection J} {i w : Dates.Sites d}

theorem align_gap (F : Dates.Sites d → ℝ) (T S : J → ℝ) (o : J)
    (i : Dates.Sites d) (u : ℝ) (j : J) :
    ‖turn (u*delay S o j)-turn (F i*delay T o j)‖ ≤ distanceTo F T o i (vector (S,u)) := by
  let y := line F T i
  let z := vector (S,u)
  have a : turn (u*delay S o j) = conj (z o)*z j := by
    simp [delay,z,vector,turn,sub_eq_add_neg,mul_add,mul_neg,phase_add,phase_neg]
    ring
  have b : turn (F i*delay T o j) = conj (y o)*y j := by
    simp [delay,y,line,turn,sub_eq_add_neg,mul_add,mul_neg,phase_add,phase_neg]
    ring
  have e : y o*(conj (z o)*z j-conj (y o)*y j) = (align y o z-y) j := by
    have k : y o*conj (y o) = 1 := by rw [mul_comm]; exact neutral _
    rw [mul_sub,← mul_assoc,← mul_assoc,k,one_mul]
    rfl
  have q := norm_le_pi_norm (align y o z-y) j
  rw [← e,norm_mul,show ‖y o‖ = 1 from radius _ _ _ _,one_mul] at q
  rw [a,b]
  exact q

theorem drifts (T S : J → ℝ) (o j : J) : |delay T o j-delay S o j| ≤ 2*‖S-T‖ := by
  rw [show delay T o j-delay S o j = (S-T) o-(S-T) j by simp [delay];ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add (norm_le_pi_norm (S-T) o) (norm_le_pi_norm (S-T) j))

theorem defects (F : Dates.Sites d → ℝ) (T S : J → ℝ) (o : J)
    (i : Dates.Sites d) (u : ℝ) (j : J) :
    let x := (u-F i)*delay T o j
    4*|x-round x| ≤ 4*π*(|u| *‖S-T‖)+distanceTo F T o i (vector (S,u)) := by
  intro x
  apply (chord_error x).trans
  rw [show x=u*delay T o j-F i*delay T o j by unfold x;ring,← length]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (turn (u*delay S o j)) _).trans
    (add_le_add ((short _ _).trans ?_) (align_gap _ _ _ _ _ _ _))
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (drifts _ _ _ _) (abs_nonneg u)) (by positivity)).trans_eq (by ring)

end
end ModularTime.Traces
