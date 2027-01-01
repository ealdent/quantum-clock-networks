import GowdyHistoryStrongData
import GowdyHistoryTestPass
import GowdyHistoryWeak

/-! # Evolution specified by moving tests with continuous residual -/
noncomputable section
namespace ADM.Gowdy.History.Dynamics
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
open Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {G : ℝ → Submodule ℂ (E × E)} {x y z : ℝ → E}

/-- A time-dependent test with prescribed continuous residual z. -/
def Driven (G : ℝ → Submodule ℂ (E × E)) (x z : ℝ → E) : Prop :=
  Differentiable ℝ x ∧ Continuous z ∧
    ∀ b, (x b,Complex.I • (deriv x b - z b)) ∈ G b

def ByParts (G : ℝ → Submodule ℂ (E × E)) (y : ℝ → E) : Prop :=
  Continuous y ∧ ∀ x z, Driven G x z → ∀ b,
    HasDerivAt (fun t => ⟪x t,y t⟫_ℂ) ⟪z b,y b⟫_ℂ b

def SymmetricGraphs (G : ℝ → Submodule ℂ (E × E)) : Prop :=
  ∀ b x y z w, (x,y) ∈ G b → (z,w) ∈ G b → ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ

theorem Driven.pairing (hx : Driven G x z) (hs : SymmetricGraphs G)
    (hy : y ∈ strongPaths G) (b : ℝ) :
    HasDerivAt (fun t => ⟪x t,y t⟫_ℂ) ⟪z b,y b⟫_ℂ b := by
  have he := hs b _ _ _ _ (hx.2.2 b) (hy.2 b)
  rw [inner_smul_left,inner_smul_right,Complex.conj_I,neg_mul,← mul_neg] at he
  have hh := mul_left_cancel₀ Complex.I_ne_zero he
  refine ((hx.1 b).hasDerivAt.inner ℂ (hy.1 b).hasDerivAt).congr_deriv ?_
  rw [← hh,inner_sub_left]
  abel

theorem strong_byParts (hs : SymmetricGraphs G) (hy : y ∈ strongPaths G) :
    ByParts G y :=
  ⟨hy.1.continuous,fun _ _ hx => hx.pairing hs hy⟩

theorem ByParts.constant (hy : ByParts G y) (hx : x ∈ strongPaths G) (a b : ℝ) :
    ⟪x b,y b⟫_ℂ = ⟪x a,y a⟫_ℂ := by
  have hd : Driven G x (fun _ => 0) := ⟨hx.1,continuous_const,fun t => by
    rw [sub_zero]; exact hx.2 t⟩
  have he (t : ℝ) := hy.2 _ _ hd t
  simp only [inner_zero_left] at he
  exact is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) b a

#print axioms Driven
#print axioms ByParts
#print axioms SymmetricGraphs
#print axioms Driven.pairing
#print axioms strong_byParts
#print axioms ByParts.constant

end ADM.Gowdy.History.Dynamics
