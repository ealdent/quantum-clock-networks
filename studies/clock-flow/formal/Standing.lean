import ClockFlow.Silence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Interior Dirichlet nodes for N return measurements. These are
frequencies of an exactly soluble finite stationary example. -/
noncomputable section
namespace ClockFlow.Gallery
open Real Finset FiniteSignal
variable {N j k l : ℕ}

def β (N j : ℕ) := ((j:ℝ)+1)*π/(N+2:ℝ)

theorem step_pos (N j : ℕ) : 0 < β N j := by unfold β; positivity

theorem less (h : j ≤ N) : β N j < π := by
  rw [β,div_lt_iff₀ (by positivity),mul_comm π]
  apply mul_lt_mul_of_pos_right _ pi_pos
  linarith [show (j:ℝ) ≤ N by exact_mod_cast h]

theorem gap (N j : ℕ) : tilt N < β N j := by
  rw [tilt,β]
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith [pi_pos,show 0 ≤ (j:ℝ) by positivity]

theorem flip (h : j ≤ N) : β N (N-j) = π - β N j := by
  rw [β,β,Nat.cast_sub h]
  field_simp
  ring

theorem decreasing (h : k ≤ N) (p : j < k) : cos (β N k) < cos (β N j) := by
  apply cos_lt_cos_of_nonneg_of_le_pi (step_pos _ _).le (less h).le
  rw [β,β]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_right p 1) pi_pos

theorem bounded (h : j ≤ N) : |cos (β N j)| < cos (tilt N) := by
  have w {i : ℕ} (e : i ≤ N) : cos (β N i) < cos (tilt N) :=
    cos_lt_cos_of_nonneg_of_le_pi (tilt_pos N).le (less e).le (gap N i)
  have v := w (Nat.sub_le N j)
  rw [flip h,cos_pi_sub] at v
  exact abs_lt.mpr ⟨by linarith,w h⟩

def θ (N j : ℕ) := arccos (cos (β N j)/cos (tilt N))

theorem ratio (h : j ≤ N) : |cos (β N j)/cos (tilt N)| < 1 := by
  rw [abs_div,abs_of_pos (tilt_cos N),div_lt_iff₀ (tilt_cos N),one_mul]
  exact bounded h

theorem theta_cos (h : j ≤ N) : cos (θ N j) = cos (β N j)/cos (tilt N) := by
  obtain ⟨x,y⟩ := abs_lt.mp (ratio h)
  exact cos_arccos x.le y.le

theorem theta_pos (h : j ≤ N) : 0 < sin (θ N j) := by
  have p := ratio h
  rw [← theta_cos h] at p
  rw [θ,sin_arccos]
  exact sqrt_pos.mpr (by rw [← theta_cos h]; nlinarith [(abs_lt.mp p).1,(abs_lt.mp p).2])

theorem edge (N j : ℕ) : (N+2:ℝ)*β N j = (↑(j+1:ℕ):ℝ)*π := by
  rw [β,Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]

theorem against (N j : ℕ) : sin ((N+2:ℝ) * β N j) = 0 := by rw [edge,sin_nat_mul_pi]

theorem symmetry (N j k : ℕ) : ((j:ℝ)+1)*β N k = ((k:ℝ)+1)*β N j := by
  unfold β
  ring

end ClockFlow.Gallery
