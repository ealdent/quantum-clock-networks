import GowdyArealReadoutBase

/-! # Exact translation law of the gravitational mean measurement -/
noncomputable section
namespace ADM.Gowdy.ArealReadout
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealFree ArealNested
open ArealMass (M)
open Physical (fixed)
open Real
open scoped InnerProductSpace ENNReal
variable (e : Sign)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def output (D : Dynamics (Kin (Kin E))) (a b : ℝ) (x : Kin (Kin E)) :=
  position (D.U a b x)

theorem output_ae (D : Dynamics (Kin (Kin E))) (a b : ℝ) (V : ℝ → Op E)
    (hD : ∀ x : Kin (Kin E), ⇑(D.U a b x) =ᵐ[volume]
      fun l => ArealHilbert.pair (V l) (shear e l a b) (x l))
    (B : ℝ) (x : Kin (Kin E)) :
    ∀ᵐ l : ℝ, ∀ᵐ q : ℝ,
      ‖output D a b (boost e B x) l q‖ = ‖output D a b x l (q - (b-a)*B)‖ := by
  unfold output
  filter_upwards [position_ae (D.U a b (boost e B x)),position_ae (D.U a b x),
    hD (boost e B x),hD x,boost_ae e B x] with l hb hx hb' hx' hk
  have h := translate (shear e l a b) (kick e B l) (V l) (x l)
  rw [compensate] at h
  rw [hb,hx,hb',hx',hk]
  exact h

theorem law_shift (a b B : ℝ) (x : Full) :
    law (output (dynamics e) a b (boost e B x)) =
      (law (output (dynamics e) a b x)).map (fun q : ℝ => q + (b-a)*B) :=
  law_translate _ (output_ae e (dynamics e) a b
    (fun l => waves e (time l a) (time l b)) (direct_ae e a b) B x)

theorem output_unit (D : Dynamics (Kin (Kin E))) (a b : ℝ) (x : Kin (Kin E)) :
    ‖output D a b x‖ = ‖x‖ := by simp only [output,LinearIsometryEquiv.norm_map]

theorem readout_probability (a b B : ℝ) {x : Full} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (law (output (dynamics e) a b (boost e B x))) :=
  law_probability ((output_unit _ _ _ _).trans (((boost e B).norm_map x).trans hx))

#print axioms output_ae
#print axioms law_shift
#print axioms output_unit
#print axioms readout_probability

end ADM.Gowdy.ArealReadout
