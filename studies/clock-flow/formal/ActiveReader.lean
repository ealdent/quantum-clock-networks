import ClockFlow.SameMarginals

/-! Exact split of an arbitrary clicked input into an invariant
ray and the written orthogonal complement, at every tested date. -/
noncomputable section
namespace ClockFlow.Reader
open Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : H} {q p : ℝ} {P : H →ₗ[ℂ] H} {U : H ≃ₗᵢ[ℂ] H}

def residual (s z : H) := z - inner ℂ s z • s

theorem orthogonal (sz : ‖s‖ = 1) (z : H) : inner ℂ s (residual s z) = 0 := by
  rw [residual,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,sz]
  simp

theorem exact_read (sz : ‖s‖ = 1) (ready : P s = s) (idle : U s = s)
    (z : H) (moves : P (U (residual s z)) = 0) :
    ‖P (U z)‖^2 = ‖inner ℂ s z‖^2 := by
  rw [residual,map_sub,map_smul,idle,map_sub,map_smul,ready,sub_eq_zero] at moves
  rw [moves,norm_smul,sz,mul_one]

theorem optimal {ι : Type*} [Fintype ι] (sz : ‖s‖ = 1) (ready : P s = s)
    (idle : U s = s) (z : ι → H) (moves : ∀ i, P (U (residual s (z i))) = 0)
    (hq : 0 < q) (mass : ∑ i, ‖inner ℂ s (z i)‖^2 = q^2*p) :
    (∑ i, ‖P (U (z i))‖^2)/q = q*p := by
  rw [sum_congr rfl (fun i _ => exact_read sz ready idle (z i) (moves i)),mass]
  field_simp

theorem dominant (p : ℝ) (h : 1/2 ≤ p) :
    |p-(1-p)| = max 0 (2*p-1) := by rw [abs_of_nonneg (by linarith),max_eq_right (by linarith)]; ring

end ClockFlow.Reader
