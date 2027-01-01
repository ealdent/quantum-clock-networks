import GowdyArealHilbertWaves

/-! # Exchange the time coordinate with log area on L² without point evaluation -/
noncomputable section
namespace ADM.Gowdy.ArealSwitch
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (e : Sign)

/-- Reflection of the displayed time coordinate for the expanding branch. -/
def turn (b : ℝ) := -e.val*b

theorem turn_twice (b : ℝ) : turn e (turn e b) = b := by
  unfold turn
  linear_combination b*e.property

theorem preserves : MeasurePreserving (turn e) (volume : Measure ℝ) volume := by
  rcases cases_sign e with h|h
  · rw [show turn e = fun x => -x by funext x; simp [turn,h]]
    exact Measure.measurePreserving_neg _
  · rw [show turn e = id by funext x; simp [turn,h]]
    exact MeasurePreserving.id _

private def flipMap : Kin E →ₗᵢ[ℂ] Kin E :=
  Lp.compMeasurePreservingₗᵢ ℂ (turn e) (preserves e)

private theorem map_ae (x : Kin E) :
    ⇑(flipMap e x) =ᵐ[volume] fun b => x (turn e b) :=
  Lp.coeFn_compMeasurePreserving x (preserves e)

private theorem twice (x : Kin E) : flipMap e (flipMap e x) = x := by
  apply Lp.ext
  filter_upwards [map_ae e (flipMap e x),
    (preserves e).quasiMeasurePreserving.ae (map_ae e x)] with b hb hb'
  rw [hb,hb',turn_twice]

def reverseAxis : Op (Kin E) where
  __ := flipMap e
  invFun := flipMap e
  left_inv := twice e
  right_inv := twice e

theorem reverse_ae (x : Kin E) :
    ⇑(reverseAxis e x) =ᵐ[volume] fun b => x (turn e b) := map_ae e x

def changeAxis (q : ℝ) : Op (Kin E) :=
  (reverseAxis e).trans (shift (e.val*q))

theorem pull (q : ℝ) :
    MeasurePreserving (fun b => q - e.val*b) (volume : Measure ℝ) volume := by
  have h := (preserves e).comp (measurePreserving_sub_right volume (e.val*q))
  have he : turn e ∘ (fun b => b - e.val*q) = fun b => q - e.val*b := by
    funext b
    simp only [Function.comp_apply,turn]
    linear_combination q*e.property
  rw [he] at h
  exact h

theorem axis_ae (q : ℝ) (x : Kin E) :
    ⇑(changeAxis e q x) =ᵐ[volume] fun b => x (q - e.val*b) := by
  refine (shift_ae (e.val*q) (reverseAxis e x)).trans ?_
  filter_upwards [(measurePreserving_sub_right volume (e.val*q)).quasiMeasurePreserving.ae
    (reverse_ae e x)] with b h
  rw [h]
  congr 1
  unfold turn
  linear_combination q*e.property

#print axioms turn_twice
#print axioms preserves
#print axioms reverse_ae
#print axioms pull
#print axioms axis_ae

end ADM.Gowdy.ArealSwitch
