import Formal.ClockDateEdgesMeter

/-!
The same reader realizes equal errors at every date, hence optimizes both the uniform mean and the worst label. The dual bound applies to any competitor.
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

theorem single (h : Dials P J) (u v : ℝ) (o i : I) :
    probability (meter P o i) (list P J u v i) = (avg (Fintype.card I) u v)^2 := by
  have b : (if o = i then 1-base P else 0) * list P J u v i = 0 := by
    split
    · rw [sub_mul,one_mul,list,← mul_assoc,← mul_assoc,left h,sub_self]
    rw [zero_mul]
  have e := congrArg Matrix.trace (compress h u v i)
  rw [Matrix.trace_mul_cycle,h.proj,Matrix.trace_smul,(h.states i).normalized] at e
  rw [probability,meter,op,LinearMap.toMatrix'_toLin',fill,add_mul,b,add_zero,list,
    ← mul_assoc,← mul_assoc,compress h,Matrix.smul_mul,Matrix.trace_smul,e]
  simp [Complex.real_smul,pow_two]

theorem exact_error (h : Dials P J) (u v : ℝ) (o : I) :
    DateReader.errors (meter P o) (list P J u v) = cost (Fintype.card I) u v := by
  simp only [DateReader.errors,DateReader.mistake,single h,sum_const,card_univ,
    nsmul_eq_mul,cost]

theorem optimum (h : Dials P J) (a : Amplitudes (Fintype.card I) u v)
    (p : 0 < avg (Fintype.card I) u v) (o : I) {L : (I → Operator Z) → Prop}
    (b : L (meter P o)) :
    best (list P J u v) L = cost (Fintype.card I) u v := by
  have t : cost (Fintype.card I) u v ∈ DateRisk.scores (list P J u v) L :=
    ⟨_,complete h o,b,exact_error h u v o⟩
  refine le_antisymm (csInf_le (DateRisk.bounded (state h a) _) t) (le_csInf ⟨_,t⟩ ?_)
  rintro _ ⟨N,e,_,rfl⟩
  exact lower h a p e

theorem worst (h : Dials P J) (a : Amplitudes (Fintype.card I) u v)
    (p : 0 < avg (Fintype.card I) u v) (m : Reservoir.POVM M) :
    ∃ i, 1-(avg (Fintype.card I) u v)^2 ≤ DateReader.mistake M (list P J u v) i := by
  by_contra! b
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp a.nonempty
  have z := sum_lt_sum (s:=univ) (fun i _ => (b i).le) ⟨i,mem_univ _,b i⟩
  rw [sum_const,card_univ,nsmul_eq_mul] at z
  exact not_lt_of_ge (lower h a p m) z

end ClockNetwork.DateEdges
