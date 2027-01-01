import GowdyArealCovariantDial
import GowdyArealHilbertDirect

/-! # The exact global translation law in log orbit area -/
noncomputable section
namespace ADM.Gowdy.ArealCovariant
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealFree ArealEnergy
open ArealMass (M)
open Real
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open ArealReadout (position position_ae)
open ArealNested
variable [CompleteSpace E]

theorem dial_translated (σ : Bool) (x y : Packet E) (d : ℝ) (V : ℝ → Op E)
    (hy : ⇑y =ᵐ[volume] fun l => ArealHilbert.pair (V l) (d / mass l) (x l)) :
    ⇑(dial σ y) =ᵐ[volume] fun l => lift (V l) (shift d (dial σ x l)) := by
  refine (dial_ae σ y).trans ?_
  filter_upwards [hy,dial_ae σ x] with l h h'
  rw [h,h']
  exact display_evolved σ (mass_pos l) d (V l) (x l)

theorem channel_law (σ : Bool) (x y : Packet E) (d : ℝ) (V : ℝ → Op E)
    (hy : ⇑y =ᵐ[volume] fun l => ArealHilbert.pair (V l) (d / mass l) (x l)) :
    law (dial σ y) = (law (dial σ x)).map (fun q => q+d) := by
  apply law_translate
  filter_upwards [dial_ae σ x,dial_ae σ y,hy] with l hx hy' h
  rw [hy',hx,h]
  exact display_norm σ (mass_pos l) d (V l) (x l)

theorem translated (x y : Packet E) (d : ℝ) (V : ℝ → Op E)
    (hy : ⇑y =ᵐ[volume] fun l => ArealHilbert.pair (V l) (d / mass l) (x l)) :
    probability y = (probability x).map (fun q => q+d) := by
  unfold probability
  rw [channel_law true x y d V hy,channel_law false x y d V hy,
    Measure.map_add _ _ (by fun_prop)]

theorem gravity_law (e : Sign) (a b : ℝ) (x : Full) :
    probability ((dynamics e).U a b x) =
      (probability x).map (fun q => q + e.val*(b-a)) :=
  translated x _ _ (fun l => waves e (time l a) (time l b)) (direct_ae e a b x)

#print axioms dial_translated
#print axioms channel_law
#print axioms translated
#print axioms gravity_law

end ADM.Gowdy.ArealCovariant
