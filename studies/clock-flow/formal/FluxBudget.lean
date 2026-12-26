import ClockFlow.FluxExtraction

/-! Linear feasibility test for a common state of two records.
Actual two marginal matrices are specified. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexOrder ComplexConjugate
variable {I : Type*} [Fintype I]

def residual (A : Edge I) (g : I → ℝ) : Edge I := fun i j => A i j + (g i - g j)
def Feasible (p : I → ℝ) (A : Edge I) :=
  ∃ g, Budget (fun i => 2*p i) (residual A g)
def Conserves (W : Double I) :=
  ∀ (E : I → ℝ) (x y : I × I), W x y ≠ 0 → E x.1 + E x.2 = E y.1 + E y.2

structure Coupling [DecidableEq I] (p : I → ℝ) (W : Double I) : Prop where
  pos : W.PosSemidef
  left : ∀ i k, ∑ j, W (i,j) (k,j) = if i = k then (p i : ℂ) else 0
  right : ∀ i k, ∑ j, W (j,i) (j,k) = if i = k then (p i : ℂ) else 0

variable {A : Edge I} {p : I → ℝ} {W : Double I}

omit [Fintype I] in
theorem residual_skew (h : Skew A) (g : I → ℝ) : Skew (residual A g) := by
  intro i j
  simp only [residual,h i j]
  ring

theorem same_flux [Nonempty I] (g : I → ℝ) (A : Edge I)
    {B C : Obs I} (k : Pair B C) : flux (residual A g) B C = flux A B C := by
  have z : Flat (gradient g) := by intro i j l; unfold curl gradient; ring
  have s : Skew (gradient g) := by intro i j; unfold gradient; ring
  have l := (current_zero s).mpr z B C k
  have u : flux (residual A g) B C = flux A B C + flux (gradient g) B C := by
    simp only [flux,residual,gradient,add_mul,sum_add_distrib]
  rw [u,l,add_zero]

variable [DecidableEq I]

theorem Coupling.mass (h : Coupling p W) (i : I) :
    ∑ j, (W (i,j) (i,j)).re = p i := by
  rw [← Complex.re_sum,h.left,if_pos rfl,Complex.ofReal_re]

theorem Coupling.normal (h : Coupling p W) (u : ∑ i, p i = 1) :
    trace W = 1 := by
  rw [trace,Fintype.sum_prod_type]
  simp only [diag_apply,h.left,if_true,← Complex.ofReal_sum,u,Complex.ofReal_one]

theorem necessity [Nonempty I] (h : Coupling p W) (s : Skew A) (f : Fits W A) :
    Feasible p A := by
  obtain ⟨g,b⟩ := gap h.pos.isHermitian f s
  refine ⟨g,fun i => ?_⟩
  have e := symmetry h.pos.isHermitian f
  calc
    _ ≤ ∑ j, 2*(W (i,j) (i,j)).re := by
      apply sum_le_sum
      intro j _
      rw [residual,← b]
      have v := cross_bound h.pos (i,j) (j,i)
      have k : W (j,i) (j,i) = W (i,j) (i,j) := e (j,i)
      rw [k,← two_mul] at v
      exact v
    _ = 2*p i := by rw [← mul_sum,h.mass]

theorem Conserves.stationary (h : Conserves W) (E : I → ℝ) :
    let H := diagonal (fun x : I × I => ((E x.1 + E x.2 : ℝ) : ℂ))
    H * W = W * H := by
  intro H
  ext x y : 1
  unfold H
  rw [diagonal_mul,mul_diagonal]
  by_cases u : W x y = 0
  · simp [u]
  rw [h E x y u,mul_comm]

end ClockFlow.Flux.Record
