import GowdyVolumeUVTwoStep
import GowdyVolumeUVInferBase
import GowdyVolumeUVMeanLift

/-! # A bounded operation commuting with position tests at several slices -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}


/-- Position-square unitaries with arbitrary real coupling strength. -/
def field (n : ℕ) (g : ℝ) := constLift (site ground n (push g))

def probe (U : ℝ → ℝ → Op State) (a b : ℝ) (n : ℕ) (g : ℝ) :=
  transported U b a n (push g)

/-- The second argument lists the slices used in addition to a. -/
structure Sees (U : ℝ → ℝ → Op State) (S : Set ℝ) (a : ℝ) (T : State →L[ℂ] State) : Prop where
  now : ∀ n g x, T (field n g x) = field n g (T x)
  later : ∀ b ∈ S, ∀ n g x, T (probe U a b n g x) = probe U a b n g (T x)

theorem field_ae (n : ℕ) (g : ℝ) (x : State) :
    ∀ᵐ k : ℝ, field n g x k = site ground n (push g) (x k) := constLift_ae _ _

theorem probe_ae (hu : Propagates U) (a b : ℝ) (n : ℕ) (g : ℝ) (x : State) :
    ∀ᵐ k : ℝ, probe U a b n g x k = site ground n (rotated k b a n (push g)) (x k) :=
  hu.transported_ae _ _ _ _ _

def sandwich (U : ℝ → ℝ → Op State) (a b : ℝ) (n : ℕ) (h r : ℝ) :=
  ((field n h).trans (probe U a b n r)).trans (field n (-h))

theorem Sees.sandwich_eq (ht : Sees U S a T) (hb : b ∈ S) (n : ℕ) (h r : ℝ) (x : State) :
    T (sandwich U a b n h r x) = sandwich U a b n h r (T x) := by
  simp only [sandwich,LinearIsometryEquiv.trans_apply,ht.now,ht.later b hb]

theorem rotated_eq (hk : k ≠ 0) (a b : ℝ) (n : ℕ) (W : Op Oscillator) :
    rotated k b a n W = ((localOp (omega k n) a b).trans W).trans
      (localOp (omega k n) b a) := by
  rw [rotated,bare,if_neg hk,localOp_symm]

theorem sandwich_ae (hu : Propagates U) (a b : ℝ) (n : ℕ) (h r : ℝ) (x : State) :
    ∀ᵐ k : ℝ, sandwich U a b n h r x k =
      site ground n (twoStep (omega k n) a b h r) (x k) := by
  have h0 : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h0,field_ae n h x,probe_ae hu a b n r (field n h x),
    field_ae n (-h) (probe U a b n r (field n h x))] with k hk hv hv' hv''
  change field n (-h) (probe U a b n r (field n h x)) k = _
  rw [hv'',hv',hv,rotated_eq hk]
  simp only [twoStep,Product.site_trans,LinearIsometryEquiv.trans_apply]

#print axioms field_ae
#print axioms probe_ae
#print axioms Sees.sandwich_eq
#print axioms rotated_eq
#print axioms sandwich_ae

end ADM.Gowdy.VolumeUV.Rigidity
