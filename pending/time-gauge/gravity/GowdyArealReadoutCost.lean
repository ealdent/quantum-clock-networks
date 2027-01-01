import GowdyArealReadoutBase

/-! # The clock preparation changes the scale momentum and costs quadratic energy -/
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem kick_scale (B l d : ℝ) : kick e B (l-d) = kick e (exp (-d)*B) l := by
  unfold kick M
  rw [sub_eq_add_neg,exp_add]
  ring

theorem scale_cost (B d : ℝ) (x : Kin (Kin E)) :
    shift d (boost e B x) = boost e (exp (-d)*B) (shift d x) := by
  apply Lp.ext
  refine (shift_ae _ _).trans ?_
  refine EventuallyEq.trans ?_ (boost_ae _ _ _).symm
  filter_upwards [(measurePreserving_sub_right volume d).quasiMeasurePreserving.ae
    (boost_ae e B x),shift_ae d x] with l hl hs
  rw [hl,hs,kick_scale]

theorem boost_add (A B : ℝ) (x : Kin (Kin E)) :
    boost e (A+B) x = boost e A (boost e B x) := by
  apply Lp.ext
  filter_upwards [boost_ae e (A+B) x,boost_ae e A (boost e B x),boost_ae e B x]
    with l h hA hB
  rw [h,hA,hB,← shift_add,show kick e (A+B) l = kick e A l + kick e B l by
    unfold kick; ring]

theorem recoil (B d : ℝ) (x : Kin (Kin E)) :
    boost e (-B) (shift d (boost e B x)) =
      boost e ((exp (-d)-1)*B) (shift d x) := by
  rw [scale_cost,←boost_add,show -B + exp (-d)*B = (exp (-d)-1)*B by ring]

theorem energy_cost (B l p : ℝ) :
    e.val * (p + kick e B l)^2 / (2 * M (exp l)) - e.val * p^2 / (2 * M (exp l)) =
      B*p + e.val * M (exp l) * B^2 / 2 := by
  have hp := (mass_pos l).ne'
  unfold kick
  field_simp
  ring_nf
  simp only [show e.val^3 = e.val by rw [pow_succ,e.property,one_mul],e.property]
  ring

#print axioms kick_scale
#print axioms scale_cost
#print axioms boost_add
#print axioms recoil
#print axioms energy_cost

end ADM.Gowdy.ArealReadout
