import Formal.ClockBatchSupport

/-!
Model a finite family of independent preparations with
one diagonal unitary per slot. This is the actual product
density operator on the full tuple basis.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Batch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def Unit (p : I → Z → ℂ) := ∀ k, UnitPhases (p k)
def phase (p : I → Z → ℂ) (x : I → Z) := ∏ k, p k (x k)
def plain (ρ : Mat Z) (I : Type) [Fintype I] : Mat (I → Z) :=
  fun x y => ∏ k, ρ (x k) (y k)
def input (ρ : Mat Z) (p : I → Z → ℂ) := rotate (phase p) (plain ρ I)
def tensor (v : I → Z → ℂ) (x : I → Z) := ∏ k, v k (x k)
def emit (p v : I → Z → ℂ) (x : I → Z) := phase p x * tensor v x

omit [Fintype Z] in
theorem norm (g : Unit p) : UnitPhases (phase p) := by
  intro x
  rw [phase,norm_prod]
  exact prod_eq_one fun i _ => g i _

omit [Fintype Z] in
theorem entries (ρ : Mat Z) (p : I → Z → ℂ) (x y : I → Z) :
    input ρ p x y = ∏ i, rotate (p i) ρ (x i) (y i) := by
  simp only [input,rotate,phase,plain,prod_mul_distrib,map_prod]

theorem factor (u : Z → Z → ℂ) (I : Type) [Fintype I] :
    plain (∑ j, ray (u j)) I = ∑ y : I → Z, ray (tensor (fun k => u (y k))) := by
  ext x y
  simp only [plain,Matrix.sum_apply,ray,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,
    tensor,map_prod,Fintype.prod_sum,prod_mul_distrib]

open scoped MatrixOrder in
theorem state (h : State ρ) (I : Type) [Fintype I] : State (plain ρ I) := by
  constructor
  · obtain ⟨u,e⟩ := ProgramPacking.rays h.positive
    rw [e,factor]
    apply Matrix.nonneg_iff_posSemidef.mp
    exact sum_nonneg fun _ _ => (ray_psd _).nonneg
  have b : ∑ j, ρ j j = 1 := h.normalized
  change ∑ x : I → Z, ∏ k, ρ (x k) (x k) = 1
  rw [← Fintype.prod_sum (κ:=fun _ : I => Z) (fun _ j => ρ j j)]
  exact prod_eq_one fun _ _ => b

theorem prepared (h : State ρ) (g : Unit p) : State (input ρ p) :=
  ExchangeRead.rotate_state (state h I) (norm g)

end ClockNetwork.Batch
