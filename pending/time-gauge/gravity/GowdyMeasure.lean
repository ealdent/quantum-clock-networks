import GowdyMeasureDensity

/-! # Position representation for one real tower -/
noncomputable section
namespace ADM.Gowdy.Position
open Product

theorem observe_surjective : Function.Surjective observe :=
  single.observe_surjective

def realization : Space h ≃ₗᵢ[ℂ] Wave := single.realization

#print axioms observe_surjective
#print axioms realization
end ADM.Gowdy.Position
