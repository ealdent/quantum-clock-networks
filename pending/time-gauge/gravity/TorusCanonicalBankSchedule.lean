import TorusCanonicalBankBound
import TorusCanonicalTracks

/-! # Input stability and specification of a moving physical bank -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {E : Fock.Lift.Scheme} {a s c ε : ℝ} {u : Atlas s c}
  {A : Finset Site} {K : Set ↥neutral}
variable (ρ : TorusQuantum.Width) (w : Window u a)

variable (J : Reserve E)

def bankGap (R : ℕ) (L : Finset (Multiset WaveMode)) (A : Finset Site)
    (β : ScaleTT.Frame) (h : ℝ) (n m : ℕ) (x : Fock.Space) (t : Reading a)
    (B : Fock.Space →L[ℂ] Fock.Space) : ℝ :=
  ‖actual ρ w β h n m (carrierOp J R L B) t (dial s c A 0 (J.physical R x)) -
    dial s c A 0 (free s c (carrierOp J R L B) t (J.physical R x))‖

theorem bankGap_lip (R : ℕ) (L : Finset (Multiset WaveMode))
    {n m : ℕ} (hs : carrierSites J R L ⊆ A) (hd : Disjoint A (Pair.band m))
    (β : ScaleTT.Frame) (h : ℝ) (x y : Fock.Space) (t : Reading a)
    (B : Fock.Space →L[ℂ] Fock.Space) (hb : ‖B‖ ≤ 1) :
    bankGap ρ w J R L A β h n m x t B ≤ bankGap ρ w J R L A β h n m y t B + 2 * dist x y := by
  let P := carrierOp J R L B
  let U := dial s c A 0
  let Y := actual ρ w β h n m P t
  let Z := free s c P t
  have hp : Supported A P.val := (carrierOp_supported J R L B).mono hs
  have hP := (carrierOp_norm J R L B).trans hb
  have hY : ‖Y‖ ≤ 1 := actual_norm ρ w hp hP hd n β h t
  have hZ : ‖Z‖ ≤ 1 := (observe_norm _ _).trans_le hP
  let I := J.physical R
  have h1 : ‖Y (U (I x)) - Y (U (I y))‖ ≤ dist x y := by
    rw [← map_sub,← map_sub,← map_sub]
    exact (Y.le_of_opNorm_le hY _).trans_eq
      (by rw [one_mul,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,dist_eq_norm])
  have h2 : ‖U (Z (I y)) - U (Z (I x))‖ ≤ dist x y := by
    rw [← map_sub,LinearIsometryEquiv.norm_map,← map_sub,← map_sub]
    exact (Z.le_of_opNorm_le hZ _).trans_eq
      (by rw [one_mul,LinearIsometry.norm_map,dist_comm,dist_eq_norm])
  change ‖Y (U (I x)) - U (Z (I x))‖ ≤ ‖Y (U (I y)) - U (Z (I y))‖ + 2 * dist x y
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y (U (I y))) _).trans ?_
  refine (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _ (U (Z (I y))) _).trans
    (add_le_add le_rfl h2))).trans_eq ?_
  ring

variable (L : ℕ → Finset (Multiset WaveMode)) (A : ℕ → Finset Site)

/-- One schedule independent of the operation, reading, matched frame
and compact set of radiative inputs. -/
structure BankSchedule (N n m : ℝ → ℕ) : Prop where
  grows : Tendsto N (𝓝[>] (0:ℝ)) atTop
  degree : Tendsto n (𝓝[>] (0:ℝ)) atTop
  band : Tendsto m (𝓝[>] (0:ℝ)) atTop
  disjoint : ∀ h, Disjoint (A (N h)) (Pair.band (m h))
  close : ∀ K : Set Fock.Space, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ∀ B : Fock.Space →L[ℂ] Fock.Space, ‖B‖ ≤ 1 →
        bankGap ρ w J (N h) (L (N h)) (A (N h)) β h (n h) (m h) x t B < ε

theorem radiative_second_countable (J : Reserve E) :
    SecondCountableTopology Fock.Space := by
  letI := physical_countable
  exact (J.physical 0).isometry.isEmbedding.secondCountableTopology

#print axioms bankGap_lip
#print axioms radiative_second_countable
#print axioms BankSchedule.close

end ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
