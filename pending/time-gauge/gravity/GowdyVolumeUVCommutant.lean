import GowdyVolumeUVRecoverShear
import GowdyVolumeUVOpposite
import GowdyProductBounded
import GowdyVolumeUVBoundScalar
import GowdyVolumeUVScalar

/-! # The local history of the field leaves only bounded functions of signed momentum -/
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

def both (q p : ℝ) : Op Oscillator := (push q).trans (opp p)

theorem both_scalar : Product.ScalarCommutant both := by
  intro A hc
  exact two_shears A (fun g x => by
    simpa only [both,LinearIsometryEquiv.trans_apply,opp_zero] using hc g 0 x)
    (fun g x => by
      simpa only [both,LinearIsometryEquiv.trans_apply,push_zero] using hc 0 g x)

def tests (i : ℕ × ℝ × ℝ) : Op Radiation := site ground i.1 (both i.2.1 i.2.2)

theorem tests_scalar (A : Radiation →L[ℂ] Radiation)
    (hc : ∀ i x, A (tests i x) = tests i (A x)) :
    ∃ c : ℂ, ∀ x, A x = c • x :=
  Product.scalar_bounded ground (fun _ => both) (fun _ => both_scalar) A
    (fun i q p => hc (i,q,p))

theorem tests_eq (n : ℕ) (q p : ℝ) (x : State) :
    constLift (tests (n,q,p)) x = constLift (site ground n (opp p)) (field n q x) := by
  symm
  apply VolumeUVDirect.constLift_comp
  intro y
  simp only [tests,both,Product.site_trans,LinearIsometryEquiv.trans_apply]

theorem Sees.tests_comm (h : Sees U S a T) (hu : Propagates U)
    (hs : a ∈ closure (S \ {a})) (i : ℕ × ℝ × ℝ) (x : State) :
    T (constLift (tests i) x) = constLift (tests i) (T x) := by
  obtain ⟨n,q,p⟩ := i
  rw [tests_eq, tests_eq, h.opposite hu hs, h.now]

def Multiplier (T : State →L[ℂ] State) : Prop :=
  ∃ c : ℝ → ℂ, StronglyMeasurable c ∧ (∀ᵐ k : ℝ, ‖c k‖ ≤ ‖T‖) ∧
    ∀ X : State, ∀ᵐ k : ℝ, T X k = c k • X k

theorem Sees.multiplier (h : Sees U S a T) (hu : Propagates U)
    (hs : a ∈ closure (S \ {a})) : Multiplier T :=
  VolumeUVDirect.tensor_multiplier Ω vacuum_unit tests tests_scalar T
    (h.tests_comm hu hs) (h.locality hu hs)

theorem Multiplier.commutes (h : Multiplier T) {V : Op State} {v : ℝ → Op Radiation}
    (hv : ∀ x : State, ∀ᵐ k : ℝ, V x k = v k (x k)) (x : State) :
    T (V x) = V (T x) := by
  obtain ⟨c,_,_,hc⟩ := h
  apply Lp.ext
  filter_upwards [hc (V x),hv (T x),hc x,hv x] with k ht h1 h2 h3
  rw [ht,h1,h2,h3,map_smul]

theorem Multiplier.sees (h : Multiplier T) (hu : Propagates U) : Sees U S a T where
  now n g := h.commutes (v := fun _ => site ground n (push g)) (field_ae n g)
  later b _ n g := h.commutes (v := fun k => site ground n (rotated k b a n (push g)))
    (probe_ae hu a b n g)

theorem commutant_iff (hu : Propagates U) (hs : a ∈ closure (S \ {a})) :
    Sees U S a T ↔ Multiplier T := ⟨fun h => h.multiplier hu hs, fun h => h.sees hu⟩

#print axioms both_scalar
#print axioms tests_scalar
#print axioms tests_eq
#print axioms Sees.tests_comm
#print axioms Sees.multiplier
#print axioms Multiplier.commutes
#print axioms Multiplier.sees
#print axioms commutant_iff

end ADM.Gowdy.VolumeUV.Rigidity
