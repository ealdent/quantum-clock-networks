import Formal.ClockDateEdgesOptimal

/-!
The ideal clock measurement is a complete, sharp and conserving reader on the perturbed input too. Its settings depend only on the original basis.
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

def fill (P : I → Mat Z) (o i : I) :=
  P i + if o = i then 1-base P else 0

def meter (P : I → Mat Z) (o i : I) := op (fill P o i)

theorem sharp (h : Dials P J) (o i : I) : Storage.Sharp (meter P o i) := by
  have w : (fill P o i).IsHermitian ∧ fill P o i * fill P o i = fill P o i := by
    unfold fill
    split
    · have t := (psd h).isHermitian
      refine ⟨(h.states i).positive.isHermitian.add (Matrix.isHermitian_one.sub t),?_⟩
      rw [add_mul,mul_add,h.proj,mul_sub,mul_one,corners h,sub_self,add_zero,mul_add,
        sub_mul,one_mul,present h,sub_self,zero_add,sub_mul,one_mul,mul_sub,mul_one,
        full h,sub_self,sub_zero]
    rw [add_zero]
    exact ⟨(h.states i).positive.isHermitian,h.proj i⟩
  exact ⟨BinarySign.symmetric w.1,fun v => by rw [meter,op,← Matrix.toLin'_mul_apply,w.2]⟩

theorem complete (h : Dials P J) (o : I) : Reservoir.POVM (meter P o) := by
  refine ⟨fun i => Storage.yes_effect (sharp h o i),?_⟩
  have b : ∑ i, fill P o i = 1 := by
    simp only [fill,sum_add_distrib,sum_ite_eq,mem_univ,if_true,base,add_sub_cancel]
  rw [show meter P o = fun i => Matrix.toLin' (fill P o i) by rfl,
    ← map_sum,b,Matrix.toLin'_one]
  rfl

theorem legal (h : Dials P J) (t : ∀ i, ExchangeRead.Stationary F (P i)) (o : I) :
    Legal F (meter P o) := by
  refine ⟨complete h o,?_⟩
  have b (i : I) := Epoch.diagonal_law (t i)
  have c : Commute (Epoch.law F) (base P) :=
    Commute.sum_right univ P _ fun i _ => b i
  intro i
  rw [meter,BinarySign.matrix,fill]
  split
  · exact (b i).add_right ((Commute.one_right _).sub_right c)
  rw [add_zero]
  exact b i

end ClockNetwork.DateEdges
