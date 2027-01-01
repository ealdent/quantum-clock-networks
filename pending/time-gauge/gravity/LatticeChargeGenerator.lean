import LatticeChargeFormula

/-! # The canonical generators of the residual translations -/
noncomputable section
namespace ADM.Quantum.LatticeCharge
open TorusSpace Wheeler Filter
open TensorForm (Index Ray vector)
open LatticeTT (mode pol)
open HJ (rescale background movedMomentum movedTangent)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

theorem synth_add (S : Finset Site) (x y : Data) :
    synth S (x+y) = synth S x + synth S y := by
  have e (i : Site) : sectionField i (x+y) = sectionField i x + sectionField i y := by
    simp only [sectionField,Pi.add_apply,add_smul]
    abel
  simp only [synth,e,Finset.sum_add_distrib]

theorem synth_smul (S : Finset Site) (a : ℝ) (x : Data) :
    synth S (a • x) = a • synth S x := by
  simp only [synth,sectionField,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_add,smul_smul]

theorem partial_skew (j : I) (x p : Fields J) :
    pairing p (partialField j x) = -pairing x (partialField j p) := by
  rw [← add_eq_zero_iff_eq_neg,pairing_def,pairing_def,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  change avg (p i * chart.d j (x i)) + avg (x i * chart.d j (p i)) = 0
  have e := stokes j (p i*x i)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add] at e
  exact e

/-- With the ADM convention Ω((v,p),(w,r)) = ⟨r,v⟩-⟨p,w⟩, the
Hamiltonian vector field of charge j differentiates both physical fields
with the same sign. -/
theorem generator (S : Finset Site) (x p y r : Data) (j : I) :
    HasDerivAt (fun t : ℝ => charge S (x+t • y) (p+t • r) j)
      (pairing (synth S r) (partialField j (synth S x)) -
       pairing (partialField j (synth S p)) (synth S y)) 0 := by
  let a := pairing (synth S p) (partialField j (synth S x))
  let b := pairing (synth S r) (partialField j (synth S x)) -
    pairing (partialField j (synth S p)) (synth S y)
  let c := pairing (synth S r) (partialField j (synth S y))
  have e : (fun t : ℝ => charge S (x+t • y) (p+t • r) j) =
      fun t => a + t*b + t^2*c := by
    funext t
    rw [← synth_charge,synth_add,synth_add,synth_smul,synth_smul]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [partial_skew j (synth S y),HJ.Sample.pair_symm (synth S y)]
    dsimp only [a,b,c]
    ring
  rw [e]
  have d := (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const c)
  simpa using d

/-- The configuration velocity along an actual torus translation. -/
theorem translate_derivative (S : Finset Site) (x : Data) (j : I) (l : J) (y : Point) :
    HasDerivAt (fun t : ℝ => eval (y+t • axis j) (synth S x l))
      (eval y (partialField j (synth S x) l)) 0 := by
  simpa only [zero_smul,add_zero] using hasDerivAt_axis j (synth S x l) y 0

#print axioms partial_skew
#print axioms generator
#print axioms translate_derivative
end ADM.Quantum.LatticeCharge
