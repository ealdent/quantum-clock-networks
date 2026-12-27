import Formal.ClockOrbitReadAlternating

/-!
Each operator acts on orderings of the same labels.
All orderings in its support have the same one-slot
total energies and acquire the same common diagonal phase.
The inconclusive effect respects both symmetries too.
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

-- Use the same classical equality instances as in Batch.chance and BinarySign.mat.
attribute [-instance] Subtype.instDecidableEq Fintype.decidablePiFintype

def tag (d : Z → ℂ) (x : I → Z) := ∏ k, d (x k)

def Legal (H : Z → ℝ) (M : Operator (I → Z)) :=
  (∀ k : I, Commute (Matrix.diagonal (fun x : I → Z => (H (x k) : ℂ))) (mat M)) ∧
    ∀ d : Z → ℂ, Commute (Matrix.diagonal (tag d)) (mat M)

theorem entry (L : Form Z) (i j : Z) :
    mat (click L) i j = (factor L : ℂ) * L (Meter.ket j) * conj (L (Meter.ket i)) := by
  rw [Abstain.cell,form]

theorem invariant (q : S → Z → ℂ) (C : (S → Z) → ℂ)
    (g : ∀ σ τ : Equiv.Perm S, C (order σ) = C (order τ)) :
    Commute (Matrix.diagonal C) (mat (click (alternating q))) := by
  show _ * _ = _ * _
  ext x y : 1
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,entry]
  by_cases a : alternating q (Meter.ket x) = 0
  · rw [a,map_zero,mul_zero,mul_zero,zero_mul]
  by_cases b : alternating q (Meter.ket y) = 0
  · rw [b,mul_zero,zero_mul,mul_zero,zero_mul]
  obtain ⟨σ,rfl⟩ := supported q x a
  obtain ⟨τ,rfl⟩ := supported q y b
  rw [g σ τ,mul_comm]

omit [Fintype Z] in
theorem common (σ : Equiv.Perm S) (d : Z → ℂ) :
    tag d (order σ) = ∏ j : S, d j.val :=
  Equiv.prod_comp σ (fun j : S => d j.val)

theorem legal (h : Minimal F ρ S) (g : ExchangeRead.Stationary H ρ)
    (q : S → Z → ℂ) : Legal H (click (alternating q)) := by
  constructor
  · intro k
    exact invariant q (fun x => H (x k)) fun σ τ =>
      congrArg Complex.ofReal (level h g _ (σ k).property _ (τ k).property)
  intro d
  exact invariant q _ fun σ τ => (common σ d).trans (common τ d).symm

theorem residual {N : Operator (I → Z)} (a : Legal H M) (b : Legal H N) :
    Legal H (1-(M+N)) :=
  ⟨fun k => Abstain.residual (a.1 k) (b.1 k),
    fun d => Abstain.residual (a.2 d) (b.2 d)⟩

theorem all_laws (h : Minimal F ρ S) (g : ExchangeRead.Stationary H ρ)
    (q : Bool → S → Z → ℂ) (o : Option Bool) :
    Legal H (Abstain.record (fun f => click (alternating (q f))) o) := by
  cases o
  · exact residual (legal h g _) (legal h g _)
  exact legal h g _

end ClockNetwork.OrbitRead
