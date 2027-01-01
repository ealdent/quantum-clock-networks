import TorusCanonicalTidalSigns

/-! Creation coefficients dual to the actual chart lowering coordinates. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
open scoped Real ComplexConjugate
open ADM.Slice.Tidal
open HJ.Flow
open LatticeCharge (Site idx)
open Pair (width gain Matched)
open Real (exp)
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3300
set_option synthInstance.maxHeartbeats 300000

variable {s c t h ω : ℝ} {β : ScaleTT.Frame} {i : Site}
open TorusSpace (Point)
open LatticeTT (freq)

/-- The change-of-basis matrix taking traveling chart data to standing data. -/
def entry (j : Fin 2) (b : Bool) : ℂ := standing (fun d => if d = b then 1 else 0) j

theorem entry_apply (j : Fin 2) (z : Bool → ℂ) :
    standing z j = entry j true * z true + entry j false * z false := by
  fin_cases j <;> simp [entry,standing] <;> ring

theorem entry_conj (j : Fin 2) (b : Bool) : conj (entry j b) = entry j (!b) := by
  fin_cases j <;> cases b <;> simp [entry,standing]

/-- Expand the creation part of a linear functional on the two standing
waves, with the actual sine-first indexing of the gravitational chart. -/
def chartCreation (h : ℝ) (F : Mode.Quadratures) (b : Bool) : ℂ :=
  ∑ j : Fin 2, conj (entry j b) * Mode.standingCreation h F (TensorForm.shift j)

theorem chart_formula (h : ℝ) (F : Mode.Quadratures) (b : Bool) :
    chartCreation h F b =
      (Mode.standingCreation h F 0 +
        Fock.Convention.factor b * Mode.standingCreation h F (π/2)) / (Real.sqrt 2:ℂ) := by
  cases b <;> simp [chartCreation,Fin.sum_univ_two,entry,standing,TensorForm.shift,
    Fock.Convention.factor] <;> ring

theorem signed (c h : ℝ) (i : Site) (b : Bool) (u : Slot) (τ : ℝ) (x : Point) :
    chartCreation h (Mode.read c (TensorForm.forward_ne i.1.property) i.2 u τ x) b =
      Fock.Convention.factor b *
        Mode.signedCreation h (Mode.read c (Fock.label_ne (i,b)) i.2 u τ x) := by
  rw [chart_formula]
  have hk := TensorForm.forward_ne i.1.property
  cases b
  · rw [show Mode.signedCreation h (Mode.read c (Fock.label_ne (i,false)) i.2 u τ x)
        = _ from Mode.opposite_creation c h hk i.2 u τ x]
    simp only [Fock.Convention.factor,Bool.false_eq_true,↓reduceIte]
    linear_combination (norm := ring)
      (Mode.standingCreation h (Mode.read c hk i.2 u τ x) 0 / (Real.sqrt 2:ℂ)) * Complex.I_mul_I
  · change _ = Complex.I * Mode.signedCreation h (Mode.read c hk i.2 u τ x)
    simp only [Fock.Convention.factor,↓reduceIte,Mode.signedCreation]
    linear_combination (norm := ring)
      (Mode.standingCreation h (Mode.read c hk i.2 u τ x) 0 / (Real.sqrt 2:ℂ)) * Complex.I_mul_I

#print axioms entry_apply
#print axioms signed
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
