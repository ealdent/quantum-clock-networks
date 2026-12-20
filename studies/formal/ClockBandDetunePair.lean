import Formal.ClockBandDetuneReindex

/-!
Write the two-port experiment as a single batch with
offsets zero and s. Both probability tables coincide.
Consequently a uniform exact two-port device already
settles the full minimum over arbitrary schedules.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandDetune
open Readout Resonance Register Offset Apparatus Grouped

open PhaseDrift
open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


def ports (Z : Type) : (Bool → Z) ≃ Z × Z where
  toFun x := (x false,x true)
  invFun y k := if k then y.2 else y.1
  left_inv x := by funext k;cases k <;> rfl
  right_inv _ := rfl

def offsets (s : ℝ) (b : Bool) := if b then s else 0

omit [Fintype Z] in
theorem paired (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) (f : Bool) :
    Batch.input ρ (schedule F (offsets s) f (ExchangeRead.phase F t)) =
      (ExchangeRead.twins F ρ t s f).submatrix (ports Z) (ports Z) := by
  ext x y
  have a := Batch.pair F ρ 1 t s f x y
  have g : EnergyShell.rotate 1 ρ = ρ := by
    ext i j
    simp [EnergyShell.rotate]
  rw [g,Batch.start,one_mul] at a
  exact a

-- Use Batch.chance's classical equality on the index set of preparations.
attribute [-instance] Fintype.decidablePiFintype
local instance (priority := 2000) : DecidableEq Bool := fun a b => Classical.propDecidable (a=b)

theorem observed (T : Operator (Z × Z)) (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) (f : Bool) :
    Batch.chance (transport (ports Z) T) F ρ (offsets s) (ExchangeRead.phase F t) f =
      probability T (ExchangeRead.twins F ρ t s f) := by
  rw [Batch.chance,paired]
  exact probability_eq (ports Z) T _

theorem pair_cost {U : Bool → Operator (Z × Z)} {c : ℝ}
    (h : BandRead.TwoReader H F ρ s c U) :
    Possible (Unknown F) F ρ n ↔ 2 ≤ n := by
  refine ⟨minimum,fun b => ?_⟩
  refine ⟨Bool,inferInstance,by simpa using b,offsets s,transport (ports Z) (U true),true,
    valid _ ((Abstain.proper.mpr h.device).1 true),?_,_,⟨0,rfl⟩,?_⟩
  · rintro _ ⟨t,rfl⟩
    rw [observed]
    exact h.wrong t true
  rw [observed]
  exact h.positive.trans_eq (h.right 0 true).symm

end ClockNetwork.BandDetune
