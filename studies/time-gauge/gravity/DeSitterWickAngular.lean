import DeSitterWickTriple
import DeSitterWickEntry

/-! # Separating circular directions from creation and annihilation -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


open Triad (Side)
variable (e : Catalog) (c t : ℝ) (g : Triad)

theorem regroup (f : Signs → Bool → Bool → Bool → Space) :
    (∑ u : Bool, ∑ p : Bool, ∑ v : Bool, ∑ q : Bool, ∑ s : Bool, ∑ r : Bool,
      f (u,v,s) p q r) =
    ∑ j : Signs, ∑ p : Bool, ∑ q : Bool, ∑ r : Bool, f j p q r := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]

def circ (a b d : Side) (p q r : Bool) : ℂ :=
  direction a p * direction b q * direction d r

def leg (i : ℕ) (w : Pattern) (up p : Bool) : ℂ :=
  signed up (Triad.amp c (k e i) t) * (root p up (w i):ℂ)

def stripped (w : Pattern) (j : Signs) (p q r : Bool) : Space :=
  (leg e c t (g.i e) w j.1 p * leg e c t (g.j e) w j.2.1 q * leg e c t (g.l e) w j.2.2 r) •
  baseKet e c t (jump (g.l e) r j.2.2 (jump (g.j e) q j.2.1 (jump (g.i e) p j.1 w)))

theorem separate (a b d : Side) (w : Pattern) :
    triple e c t g a b d w = ∑ j : Signs, ∑ p : Bool, ∑ q : Bool, ∑ r : Bool,
      circ a b d p q r • stripped e c t g w j p q r := by
  rw [← regroup (fun j p q r => circ a b d p q r • stripped e c t g w j p q r)]
  simp only [triple,propagate,Finset.smul_sum,jump_away (g.ij e).symm,
    jump_away (g.jl e).symm,jump_away (g.il e).symm]
  iterate 6
    apply Finset.sum_congr rfl
    intro _ _
  simp only [singleFactor,stripped,circ,leg,smul_smul]
  congr 1
  ring

def angular (p q r : Bool) : ℂ :=
  circ .cos .cos .cos p q r - circ .sin .sin .cos p q r +
  circ .sin .cos .sin p q r + circ .cos .sin .sin p q r

theorem angular_value (p q r : Bool) :
    angular p q r = if p = q ∧ r = !p then oriented p (4 * Triad.factor) else 0 := by
  cases p <;> cases q <;> cases r <;>
    simp [angular,circ,oriented,Triad.factor_eq,direction]
  all_goals ring_nf
  all_goals
    rw [show Complex.I ^ 3 = -Complex.I by rw [show (3:ℕ) = 2+1 by rfl,pow_succ,Complex.I_sq,neg_one_mul]]
    ring

#print axioms separate
#print axioms angular_value
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
