import GowdyPhysicalTransport
import GowdyPhysicalCircle

/-! # The exact two-time unitary and the residual constraint -/
noncomputable section
namespace ADM.Gowdy.Physical
open Product Weyl Position₂ UV Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 215000

def evolution : Time → Time → Op Sector := between (transport Fock.origin)

theorem identity (s : Time) (x : Sector) : evolution s s x = x :=
  between_self (transport Fock.origin) s x

theorem composition (s t u : Time) (x : Sector) :
    evolution t u (evolution s t x) = evolution s u x :=
  between_comp (transport Fock.origin) s t u x

theorem continuity :
    Continuous (fun z : Time × Time × Sector => evolution z.1 z.2.1 z.2.2) :=
  between_joint (transport Fock.origin) (transport_continuous Fock.origin)

theorem evolution_rotate (s t : Time) (θ : ℕ → ℝ) (x : Sector) :
    rotate θ (evolution s t x) = evolution s t (rotate θ x) := by
  let T := transport Fock.origin
  have he : rotate θ ((T s).symm x) = (T s).symm (rotate θ x) := by
    apply (T s).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (transport_rotate Fock.origin s θ ((T s).symm x)).symm.trans
      (congrArg (rotate θ) ((T s).apply_symm_apply x))
  change rotate θ (T t ((T s).symm x)) = T t ((T s).symm (rotate θ x))
  rw [← he]
  exact transport_rotate _ _ _ _

theorem evolution_shift (s t : Time) (δ : ℝ) (x : Sector) :
    shift δ (evolution s t x) = evolution s t (shift δ x) :=
  evolution_rotate s t (angles δ) x

theorem evolution_fixed (s t : Time) (x : fixed) : evolution s t x.val ∈ fixed := by
  intro δ
  rw [evolution_shift,x.property δ]

def step (s t : Time) (i : ℕ) : Op H₂ :=
  Weyl.pair (Weyl.evolve (freq_pos i) s t) (Weyl.evolve (freq_pos i) s t)

theorem step_eq (s t : Time) : step s t =
    (fun i => between (fun u => two Fock.origin u i) s t) := by
  funext i
  apply LinearIsometryEquiv.ext
  intro x
  rw [between,LinearIsometryEquiv.trans_apply,two,two,pair_inverse,pair_comp]
  rfl

theorem implements (s t : Time) :
    Product.Implements Position₂.h (step s t) (evolution s t) := by
  rw [step_eq,evolution]
  exact between_local (h := Position₂.h) (U := two Fock.origin) (A := transport Fock.origin)
    (transport_implements Fock.origin) s t

def Covariant (m : ℕ → Step) (A : Op Sector) : Prop :=
  ∀ i z x, A (Local i z x) = Local i (Label.transfer (m i) z) (A x)

theorem covariant (s t : Time) : Covariant (Fock.transfer s t) (evolution s t) := by
  intro i z x
  exact implements s t i (W₂ z) _ (pair_covariance _ _ _
    (evolve_covariance (freq_pos i) s t) (evolve_covariance (freq_pos i) s t) z) x

theorem transport_covariant (s t : Time) : Covariant (Fock.transfer s t) (transport s t) := by
  intro i z x
  exact transport_implements s t i (W₂ z) _ (pair_covariance _ _ _
    (Weyl.covariance _ (Fock.determinant s t i)) (Weyl.covariance _ (Fock.determinant s t i)) z) x

#print axioms composition
#print axioms continuity
#print axioms evolution_rotate
#print axioms evolution_fixed
#print axioms implements
#print axioms covariant
#print axioms transport_covariant
end ADM.Gowdy.Physical
