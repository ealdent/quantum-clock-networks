import ChernFamilyAlgebra

/-! The longitudinal metric variation of a rotating block.
Keep all derivatives of the smearing free until the curvature contraction. -/
noncomputable section
namespace ADM.Quantum.ShapeTime.Helix
open TorusSpace Wheeler ADM.Chern
open ADM.Quantum.Chern.Family
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2048

variable {S : Type} [CommRing S]

def long (f : S) : Tensor S := ![![f,0,0],![0,0,0],![0,0,0]]

theorem long_sym (f : S) : Sym (long f) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem lower_long (a x y f : S) :
    both (block a x y) (long f) = long f := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [both,block,long,Fin.sum_univ_three]

/-- u, v, w, j, k encode terms with derivatives of the perturbation. -/
def rate (s t f u v w j k : S) : Connection S :=
  ![![![u,v,w],![v,-f*s,f*t],![w,f*t,f*s]],
    ![![j,0,0],![0,0,0],![0,0,0]],
    ![![k,0,0],![0,0,0],![0,0,0]]]

variable [Algebra ℝ S] (D : Chart S)

theorem contraction (a s t r f u v w j k : S)
    (ha : ∀ i, D.d i a = 0)
    (hs : ∀ i, D.d i s = if i = 0 then t else 0)
    (ht : ∀ i, D.d i t = if i = 0 then -s else 0)
    (hr : ∀ i, D.d i r = 0) :
    response D (coeff s t (a*s) (a*t) r) (rate s t f u v w j k) =
      -(2*a*(s^2+t^2)) * f := by
  simp [response,cyc,tr,diag,curvature,rate,coeff,slice,dT,act,Fin.sum_univ_three,
    Derivation.leibniz,smul_eq_mul,ha,hs,ht,hr]
  ring

#print axioms contraction
end ADM.Quantum.ShapeTime.Helix
