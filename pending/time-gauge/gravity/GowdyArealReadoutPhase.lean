import GowdyArealReadoutLaw
import GowdyArealHilbertTwist

/-! # The clock law ignores endpoint phases at every scale -/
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

theorem same_law {x y : Kin (Kin E)} {f : ℝ → ℂ} (hf : ∀ l, ‖f l‖ = 1)
    (hy : ⇑y =ᵐ[volume] fun l => f l • x l) :
    law (position y) = law (position x) := by
  have h : ∀ᵐ l : ℝ, ∀ᵐ q : ℝ, ‖position y l q‖ = ‖position x l (q-0)‖ := by
    filter_upwards [position_ae y,position_ae x,hy] with l hy' hx' hl
    have hs := Lp.coeFn_smul (f l) (ArealFourier.fourier.symm (x l))
    rw [hy',hx',hl,map_smul]
    filter_upwards [hs] with q hq
    rw [hq,Pi.smul_apply,norm_smul,hf,one_mul,sub_zero]
  exact (law_translate 0 h).trans (by
    rw [show (fun q : ℝ => q + 0) = id by funext q; exact add_zero q]
    exact Measure.map_id)

theorem phase_independent (F : ArealSum.Family (Kin E)) (κ a b : ℝ) (x : Kin (Kin E)) :
    law (output (twisted F κ).combine a b x) = law (output F.combine a b x) :=
  same_law (f := fun l => Weyl.phase (offset κ l a b))
    (fun l => Weyl.phase_norm (offset κ l a b)) (twisted_ae F κ a b x)

#print axioms same_law
#print axioms phase_independent

end ADM.Gowdy.ArealReadout
