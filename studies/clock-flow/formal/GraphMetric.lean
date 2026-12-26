import ClockFlow.RatioTest
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The quarter-power metric can be obtained by minimizing a
quadratic functional using only the graph of the half power. -/
noncomputable section
namespace ClockFlow.Ratio
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A B T R : E →L[ℂ] E} {U V : E ≃ₗᵢ[ℂ] E}
  {Γ : E → E → Prop} {x y h k z : E} {c : ℝ}

open MeasureTheory Set Real Filter Topology

def Twice (Γ : E → E → Prop) (x y : E) := ∃ z, Γ x z ∧ Γ z y

theorem twice_dual (d : SelfDual Γ) (p : Twice Γ x y) (q : Twice Γ h k) :
    inner ℂ y h = inner ℂ x k := by
  obtain ⟨a,b,r⟩ := p
  obtain ⟨u,v,w⟩ := q
  rw [(d _ _).mp r _ _ v,(d _ _).mp b _ _ w]

theorem twice_sub (d : SelfDual Γ) (p : Twice Γ x y) (q : Twice Γ h k) :
    Twice Γ (x-h) (y-k) := by
  obtain ⟨a,b,r⟩ := p
  obtain ⟨u,v,w⟩ := q
  refine ⟨a-u,(d _ _).mpr ?_,(d _ _).mpr ?_⟩
  · intro i j m
    rw [inner_sub_left,inner_sub_left,(d _ _).mp b i j m,(d _ _).mp v i j m]
  intro i j m
  rw [inner_sub_left,inner_sub_left,(d _ _).mp r i j m,(d _ _).mp w i j m]

def cost (x : E) (t : ℝ) (v w : E) := ‖x-v‖^2/t^2 + ‖w‖^2

theorem minimize {v w r : E} {t : ℝ} (d : SelfDual Γ) (p : Twice Γ v w)
    (q : Twice Γ w r) (m : x=v+t^2 • r) (s : 0<t) (u : Twice Γ h k) :
    cost x t v w ≤ cost x t h k := by
  have eq := twice_dual d q (twice_sub d p u)
  have a : x-h = t^2 • r+(v-h) := by rw [m]; abel
  have b : x-v = t^2 • r := by rw [m]; abel
  have e : RCLike.re (inner ℂ (t^2 • r) (v-h)) = t^2 * RCLike.re (inner ℂ w (w-k)) := by
    rw [inner_smul_left_eq_smul,eq]
    exact Complex.smul_re _ _
  have l : ‖k‖^2 = ‖w‖^2-2*RCLike.re (inner ℂ w (w-k))+‖w-k‖^2 := by
    rw [← norm_sub_sq (𝕜 := ℂ),sub_sub_cancel]
  unfold cost
  rw [a,b,norm_add_sq (𝕜 := ℂ),e,l]
  field_simp
  nlinarith [sq_nonneg ‖v-h‖,mul_nonneg (sq_nonneg t) (sq_nonneg ‖w-k‖)]

/-- The scalar spectral integral for R and the resolvent of R⁴. -/
structure MetricGraph (Γ : E → E → Prop) where
  energy : E → ℝ → ℝ
  dual : SelfDual Γ
  solve : ∀ x t, 0 < t → ∃ v w r, Twice Γ v w ∧ Twice Γ w r ∧
    x=v+t^2 • r ∧ energy x t = cost x t v w
  int : ∀ x y, Γ x y → ∀ n : ℕ, IntegrableOn (energy x) (Ioc 0 n)
  value : ∀ x y, Γ x y → Tendsto (fun n : ℕ => ∫ t in Ioc (0:ℝ) n, energy x t)
    atTop (𝓝 (π/2*‖y‖^2))

end ClockFlow.Ratio
