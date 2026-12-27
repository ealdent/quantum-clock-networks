import Formal.ClockWalkClockWeights

/-!
A single choice of one qubit reflection per event works on all finite connected networks with those event labels. Its stationary solution tests full intervention freedom and identifies equal reduced routes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}
open scoped ComplexOrder MatrixOrder
variable [Fintype V] [Fintype E] {ψ : V × Bit → ℂ}

theorem normalize (q : Zero G r M) :
    ∃ ψ, energy G r M *ᵥ ψ = 0 ∧ ClockNetwork.weight ψ = 1 := by
  obtain ⟨ψ,j,h⟩ := q
  have a : 0 < ClockNetwork.weight ψ := lt_of_le_of_ne
    (sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Ne.symm (mt (weight_zero _).mp j))
  let z := ((Real.sqrt (ClockNetwork.weight ψ)) : ℂ)⁻¹
  refine ⟨z • ψ,?_,?_⟩
  · rw [Matrix.mulVec_smul,h,smul_zero]
  have e : Complex.normSq z = (ClockNetwork.weight ψ)⁻¹ := by
    rw [show z = _ from (rfl : z = ((Real.sqrt (ClockNetwork.weight ψ)) : ℂ)⁻¹),
      Complex.normSq_inv,Complex.normSq_ofReal,Real.mul_self_sqrt a.le]
  simp only [ClockNetwork.weight,Pi.smul_apply,smul_eq_mul,map_mul,← mul_sum]
  exact e ▸ inv_mul_cancel₀ a.ne'

theorem labels (p : Probe M n) (c : Connected G r) (a : energy G r M *ᵥ ψ = 0)
    (j : ψ ≠ 0) (w : Walk G r x u) (h : Walk G r y v) :
    ray ((slice ψ r 0)⁻¹ • slice ψ x) = ray ((slice ψ r 0)⁻¹ • slice ψ y) ↔
      reduce u = reduce v := by
  rw [conditional p c a j w,conditional p c a j h,WalkProbe.rays p (clean u) (clean v)]

theorem physical (E : Type) [Fintype E] :
    ∃ (M : E → Mat Bit) (n : ℕ), Probe M n ∧
      ∀ (V : Type) (_ : Fintype V) (G : V → E → V → Prop) (r : V), Connected G r →
        (energy G r M).PosSemidef ∧ (Zero G r M ↔ Consistent G r) ∧
        (Zero G r M ↔ Free G r) ∧
        (Zero G r M → ∃ ψ, energy G r M *ᵥ ψ = 0 ∧ ClockNetwork.weight ψ = 1 ∧
          (∀ x, ClockNetwork.weight (slice ψ x) = 1/Fintype.card V) ∧
          (∀ φ, energy G r M *ᵥ φ = 0 → ∃ z : ℂ, φ = z • ψ)) := by
  obtain ⟨M,_,p⟩ := WalkProbe.available (E:=E) (k:=Fintype.card E) Nat.lt_two_pow_self.le
  refine ⟨M,_,p,fun V F G r c => ⟨positive _ _ _,criterion p c,all p c,fun q => ?_⟩⟩
  obtain ⟨ψ,a,j⟩ := normalize q
  have e : ψ ≠ 0 := mt (weight_zero _).mpr (j.trans_ne one_ne_zero)
  exact ⟨ψ,a,j,uniform p c a j,fun _ b => proportional c a e b⟩

end ClockNetwork.WalkClock
