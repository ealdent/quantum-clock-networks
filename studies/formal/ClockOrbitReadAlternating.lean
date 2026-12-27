import Formal.ClockOrbitReadDevice

/-!
Sum over all orderings of the circuit labels, with the
sign of the permutation and known slot-dependent phases.
On a product vector this is the determinant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrbitRead
open Readout Resonance Register Offset Apparatus Grouped

open CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def order (σ : Equiv.Perm S) (k : S) := (σ k).val

def coefficient (q : S → Z → ℂ) (σ : Equiv.Perm S) :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ)) * phase q (order σ)

def alternating (q : S → Z → ℂ) : Form (S → Z) where
  toFun u := ∑ σ : Equiv.Perm S, coefficient q σ * u (order σ)
  map_add' u v := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c u := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

omit [Fintype Z] in
theorem expand (q : S → Z → ℂ) (u : (S → Z) → ℂ) :
    alternating q u = ∑ σ : Equiv.Perm S, coefficient q σ * u (order σ) := rfl

def phased (p q : S → Z → ℂ) (ρ : Mat Z) (v : S → Z → ℂ) : Matrix S S ℂ :=
  Matrix.of fun i j => q j i * p j i * op ρ (v j) i

theorem determinant (p q : S → Z → ℂ) (ρ : Mat Z) (v : S → Z → ℂ) :
    alternating q (emit p (columns ρ v)) = (phased p q ρ v).det := by
  rw [expand,Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  simp only [coefficient,emit,Batch.phase,Batch.tensor,Batch.columns,phased,Matrix.of_apply,order,
    prod_mul_distrib]
  ring

omit [Fintype Z] in
theorem supported (q : S → Z → ℂ) (x : S → Z)
    (n : alternating q (Meter.ket x) ≠ 0) : ∃ σ : Equiv.Perm S, x = order σ := by
  by_contra! g
  apply n
  rw [expand]
  exact sum_eq_zero fun σ _ => by simp [Meter.ket,g σ]

end ClockNetwork.OrbitRead
