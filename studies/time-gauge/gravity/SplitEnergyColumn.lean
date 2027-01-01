import SplitWickLimitColumn
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Consequences of a column without a Hilbert representative -/
noncomputable section
namespace ADM.SplitWick.Energy
open Grid Wave Filter Topology
open scoped InnerProductSpace
variable {β κ : Type}
set_option maxHeartbeats 700000

def mass (v : Poly β κ) : ℝ := (gram v v).re

theorem mass_nonneg (v : Poly β κ) : 0 ≤ mass v := by
  by_cases hv : v = 0
  · simp [hv,mass,gram]
  exact (gram_pos hv).le

theorem schwarz (u w : Poly β κ) : Complex.normSq (gram u w) ≤ mass w * mass u := by
  letI := Grid.core (β × κ)
  have hh := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜:=ℂ) u w
  change ‖gram u w‖ * ‖gram w u‖ ≤ mass u * mass w at hh
  rw [←gram_symm w u, RCLike.norm_conj] at hh
  rw [Complex.normSq_eq_norm_sq,sq,mul_comm (mass w)]
  exact hh

variable {A : ℕ → Op β κ} {B : Wave.Form β κ} {v : Poly β κ}

/-- No uniformity in the test polynomial and no symmetry assumption is required. -/
theorem escape (h : ¬BoundedColumn B v) {y : ℕ → Poly β κ}
    (hy : ∀ u, Tendsto (fun j => gram u (y j)) atTop (𝓝 (B u v))) :
    Tendsto (fun j => mass (y j)) atTop atTop := by
  apply tendsto_atTop.2
  intro D
  unfold BoundedColumn at h
  push_neg at h
  obtain ⟨u,hu⟩ := h D
  filter_upwards [((Complex.continuous_normSq.tendsto _).comp (hy u)).eventually_const_lt hu]
    with j hj
  by_contra! hlt
  exact (not_le.mpr hj) ((schwarz u (y j)).trans (mul_le_mul_of_nonneg_right hlt.le
    (mass_nonneg u)))

theorem norm_escape (ha : Wave.Converges A B) (h : ¬BoundedColumn B v) :
    Tendsto (fun j => Real.sqrt (mass (A j v))) atTop atTop := by
  apply tendsto_atTop.2
  intro D
  filter_upwards [(escape h (fun u => ha u v)).eventually (eventually_ge_atTop (D^2))]
    with j hj
  exact (le_abs_self D).trans ((Real.sqrt_sq_eq_abs D).symm.le.trans (Real.sqrt_le_sqrt hj))

/-- The normalized variance. The formula is invariant under rescaling the input. -/
def variance (U : Op β κ) (v : Poly β κ) :=
  mass (U v) / mass v - Complex.normSq (gram v (U v)) / (mass v)^2

theorem variance_escape (ha : Wave.Converges A B) (h : ¬BoundedColumn B v) (hv : v ≠ 0) :
    Tendsto (fun j => variance (A j) v) atTop atTop := by
  simp only [variance,sub_eq_add_neg]
  exact ((escape h (fun u => ha u v)).atTop_div_const (gram_pos hv)).atTop_add
    (((Complex.continuous_normSq.tendsto _).comp (ha v v)).div_const _).neg

def Symmetric (A : ℕ → Op β κ) := ∀ j u w, gram (A j u) w = gram u (A j w)

theorem square_escape (ha : Wave.Converges A B) (h : ¬BoundedColumn B v) (hs : Symmetric A) :
    Tendsto (fun j => (gram v ((A j * A j) v)).re) atTop atTop := by
  apply (escape h (fun u => ha u v)).congr'
  exact Eventually.of_forall fun j => congrArg Complex.re (hs j v (A j v))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : Poly β κ → H) (hι : ∀ u w, ⟪ι u,ι w⟫_ℂ = gram u w)
include hι

/-- Even convergence against just the embedded polynomials to a vector is impossible.
The embedding may have any codimension. -/
theorem no_weak (ha : Wave.Converges A B) (h : ¬BoundedColumn B v)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (w : H) :
    ¬ (∀ u, Tendsto (fun j => ⟪ι u,ι (A (p j) v)⟫_ℂ) atTop (𝓝 ⟪ι u,w⟫_ℂ)) := by
  intro hw
  apply h
  refine ⟨‖w‖^2,fun u => ?_⟩
  have ht := hw u
  simp only [hι] at ht
  rw [tendsto_nhds_unique ((ha u v).comp hp) ht,Complex.normSq_eq_norm_sq,
    ←hι,show (⟪ι u,ι u⟫_ℂ).re = ‖ι u‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,
    mul_comm,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

theorem no_strong (ha : Wave.Converges A B) (h : ¬BoundedColumn B v)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (w : H) :
    ¬ Tendsto (fun j => ι (A (p j) v)) atTop (𝓝 w) := by
  intro hw
  exact no_weak ι hι ha h hp w (fun _ => tendsto_const_nhds.inner hw)

#print axioms mass
#print axioms mass_nonneg
#print axioms schwarz
#print axioms escape
#print axioms norm_escape
#print axioms variance
#print axioms variance_escape
#print axioms Symmetric
#print axioms square_escape
#print axioms no_weak
#print axioms no_strong
end ADM.SplitWick.Energy
