import Formal.ClockDateEdgesLimit

/-!
Define the possible optimal costs of finite calibrated stationary clocks at prescribed total projector overlap. Include all dimensions and ranks. A common energy law is imposed on every measurement outcome.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateEdges
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader (base Flat Legal)
open DateRisk (best)
open BandClock (band Site localClock)
variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}

def possible (η : ℝ) : Set ℝ :=
  {y | ∃ (X D : Type) (_ : Fintype X) (_ : Fintype D) (_ : Nonempty D)
      (ρ : Mat X) (F L : X → ℝ) (τ : D → ℝ) (c : ℝ),
      0 < c ∧ State ρ ∧ ExchangeRead.Stationary L ρ ∧
      let U := fun i => ExchangeRead.shifted F ρ (τ i)
      (∀ i, Flat c (U i)) ∧
      c^2 * TickLimit.cross U = η^2 ∧
      y = c * best U (Legal L)}

theorem limits (p : 0 ≤ η) (t : y ∈ possible η) :
    η^2 / DateRisk.denom η ≤ y ∧ y ≤ η^2 / DateRisk.denom (-η) := by
  obtain ⟨X,D,fx,fd,⟨o⟩,ρ,F,L,τ,c,b,a,g,h,e,rfl⟩ := t
  let V := fun i => ExchangeRead.shifted F ρ (τ i)
  have q : ∀ i, State (V i) := fun _ => ExchangeRead.rotate_state a (fun _ => ToneRead.unit _)
  obtain ⟨u,r,_⟩ := DateRisk.achieve b q h p e.le o
  have k : Legal L (DateRisk.reader c V o) :=
    ⟨u,r _ fun _ => Epoch.diagonal_law (ExchangeRead.fixed_rotate g _)⟩
  obtain ⟨s,d,w⟩ := DateRisk.interval b q h p e.le o (L:=Legal L) k
  have l := mul_le_mul_of_nonneg_left s b.le
  have z := mul_le_mul_of_nonneg_left (d.trans w) b.le
  have f : c * DateRisk.value c V = η^2 := by rw [DateRisk.value,← mul_assoc,← pow_two]; exact e
  rw [← mul_div_assoc,f] at l z
  exact ⟨l,z⟩

theorem example_mem (p : 0 < n) (a : -1 ≤ x) (b : x < n) (e : x^2 = η^2) :
    result n x ∈ possible η := by
  obtain ⟨v,h,t⟩ := physical p a b
  refine ⟨Site (n+1),Fin (n+1),inferInstance,inferInstance,inferInstance,
    input n x,localClock (n+1),energy n,DatePrecision.date,1,one_pos,v,h,
    fun i => (t i).2.1,?_,?_⟩
  · rw [one_pow,one_mul]
    exact (fixed_sum p a b).trans e
  rw [one_mul]
  exact (optimum_clock p a b (L:=Legal (energy n)) (calibrated n).1).symm

end ClockNetwork.DateEdges
