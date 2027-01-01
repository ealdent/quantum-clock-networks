import ClockFlow.Silence

/-! Norm and sum rules for the readout coefficients. The second
component accounts for at least half the energy in the two rows. -/
noncomputable section
namespace ClockFlow.FiniteSignal
open Real Finset Arrow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : E ≃ₗᵢ[ℝ] E} {a b : E} {j k m : ℕ} {t : ℝ}

def massX (t : ℝ) (j : ℕ) := ∑ k ∈ range j, (line t j k).1
def massY (t : ℝ) (j : ℕ) := ∑ k ∈ range j, (line t j k).2

theorem masses (t : ℝ) (j : ℕ) :
    massX t (j+1) = cos t * massX t j - sin t * (massY t j - sin (angles t j)) ∧
    massY t (j+1) = sin t * massX t j + cos t * (massY t j - sin (angles t j)) := by
  have f : ∑ k ∈ range (j+1), (line t j k).1 = massX t j := by
    rw [sum_range_succ,vanish le_rfl]
    exact add_zero _
  have g : ∑ k ∈ range (j+1), charge (sin (angles t j)) (line t j) k =
      massY t j - sin (angles t j) := by
    rw [sum_range_succ']
    rfl
  constructor
  · unfold massX
    simp only [line,rot,sum_sub_distrib,← mul_sum,f,g]
    rfl
  · unfold massY
    simp only [line,rot,sum_add_distrib,← mul_sum,f,g]
    rfl

theorem masses_formula (t : ℝ) (j : ℕ) :
    2*sin t * massX t j = cos t*sin (angles t j) - (j+1:ℝ)*sin t*cos (angles t j) ∧
    2 * massY t j = -(j:ℝ)*sin (angles t j) := by
  induction j with
  | zero => simp [massX,massY,angles,mul_comm]
  | succ j ih =>
    rw [(masses t j).1,(masses t j).2,Nat.cast_succ,
      show angles t (j+1) = angles t j+t by simp [angles]; ring,sin_add,cos_add]
    constructor
    · linear_combination cos t*ih.1 - (sin t)^2*ih.2
    · linear_combination ih.1 + cos t*ih.2

theorem phase_end (N : ℕ) : angles (tilt N) (N+1) = π/2 := by
  rw [angles,Nat.cast_succ,tilt]
  field_simp
  ring

theorem expense (N : ℕ) :
    ∑ k ∈ range (N+1), sin (angles (tilt N) k)^2 = ((N:ℝ)+1)/2 := by
  have h : ∑ k ∈ range (N+1), sin (angles (tilt N) k)^2 =
      ∑ k ∈ range (N+1), cos (angles (tilt N) k)^2 := by
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro i r
    have p : i ≤ N := Nat.le_of_lt_succ (mem_range.mp r)
    have j : angles (tilt N) (N+1-1-i) = π/2-angles (tilt N) i := by
      rw [← phase_end N,Nat.add_sub_cancel,angles,angles,angles,Nat.cast_succ,Nat.cast_sub p]
      ring
    rw [j,sin_pi_div_two_sub]
  have e : ∑ k ∈ range (N+1), (sin (angles (tilt N) k)^2+cos (angles (tilt N) k)^2)
      = (N:ℝ)+1 := by simp [sin_sq_add_cos_sq]
  rw [sum_add_distrib] at e
  linarith

end ClockFlow.FiniteSignal
