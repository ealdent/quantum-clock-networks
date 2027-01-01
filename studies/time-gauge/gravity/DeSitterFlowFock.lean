import DeSitterFlowRaw
import GowdyFock

/-! # Unitary implementation on the real tensor oscillator product

The reusable countable Weyl representation is indexed by an arbitrary
enumeration of the three-dimensional labels. Its criterion quantifies
over all unitaries covariant on local Weyl operators. It assumes no factorized
form of a putative implementer. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

open ADM.Gowdy
abbrev Sector := Fock.Sector
abbrev Unitary := Product.Op Sector
abbrev Enumeration := ℕ ≃ Label

def enumeration : Enumeration := Classical.choice nonempty_equiv_of_countable

variable (e : Enumeration)

def waveNumber (i : ℕ) := freq (e i)

theorem number_pos (i : ℕ) : 0 < waveNumber e i := freq_pos (e i)

def Implements (M : ℝ → Step) (U : Unitary) :=
  Fock.Covariant (fun i => M (waveNumber e i)) U

theorem criterion (M : ℝ → Step) (h : ∀ k, 0 < k → (M k).det = 1) :
    (∃ U, Implements e M U) ↔ Square M := by
  unfold Implements
  rw [Fock.criterion _ (fun i => h _ (number_pos e i))]
  exact e.summable_iff (f := fun m => ‖(M (freq m)).beta‖^2)

theorem implementable_iff {c : ℝ} (hc : c ≠ 0) (d s t : ℝ) :
    (∃ U, Implements e (fun k => transform d c k s t) U) ↔ d = 1 ∨ s = t := by
  rw [criterion _ _ (fun _ _ => transform_det _ _ _ _ _),transform_square_iff hc]

theorem fixedRaw_iff {c ρ : ℝ} (hc : c ≠ 0) (hp : 0 < ρ) (s t : ℝ) :
    (∃ U, Implements e (fun k => fixedRaw ρ c k s t) U) ↔ s = t := by
  rw [criterion _ _ (fun _ _ => fixedRaw_det hp _ _ _ _),fixedRaw_square_iff hc]

theorem raw_iff {c : ℝ} (hc : c ≠ 0) (s t : ℝ) :
    (∃ U, Implements e (fun k => raw c k s t) U) ↔ s = t := by
  rw [criterion _ _ (fun _ _ => raw_det _ _ _ _),raw_square_iff hc]

variable (c : ℝ)

def column (t : ℝ) (i : ℕ) := frame 1 c (waveNumber e i) t

theorem column_det (t : ℝ) (i : ℕ) : (column e c t i).det = 1 :=
  frame_det _ _ _ _

def plane (t : ℝ) := Fock.plane (column e c t) (column_det e c t)

theorem allowed (t : ℝ) : Product.Restricted Position.h (plane e c t) :=
  Fock.restriction _ _ (e.summable_iff.mpr (frame_square c t))

/-- Prepare the exact conformal oscillator columns from the unit reference
vacuum. This also selects phases for the two-time unitary. -/
def prepare (t : ℝ) := Product.implement Position.h (plane e c t) (allowed e c t)

theorem prepare_covariant (t : ℝ) :
    Fock.Covariant (column e c t) (prepare e c t) :=
  Fock.implement_covariant _ _ (allowed e c t)

def evolution := Product.between (prepare e c)

theorem identity (s : ℝ) (x : Sector) : evolution e c s s x = x :=
  Product.between_self _ s x

theorem composition (s t v : ℝ) (x : Sector) :
    evolution e c t v (evolution e c s t x) = evolution e c s v x :=
  Product.between_comp _ s t v x

theorem inverse_covariant (s : ℝ) (i : ℕ) (q p : ℝ) (x : Sector) :
    (prepare e c s).symm (Fock.Local i q p x) =
      Fock.Local i ((column e c s i).adj.top q p) ((column e c s i).adj.bot q p)
        ((prepare e c s).symm x) := by
  apply (prepare e c s).injective
  rw [LinearIsometryEquiv.apply_symm_apply,prepare_covariant e c s,
    LinearIsometryEquiv.apply_symm_apply,← comp_top,← comp_bot,
    right_inverse (column_det e c s i)]
  simp [ident,Step.top,Step.bot]

theorem covariance (s t : ℝ) :
    Implements e (fun k => corrected c k s t) (evolution e c s t) := by
  intro i q p x
  change prepare e c t ((prepare e c s).symm (Fock.Local i q p x)) =
    Fock.Local i ((transfer (column e c s i) (column e c t i)).top q p)
      ((transfer (column e c s i) (column e c t i)).bot q p)
      (prepare e c t ((prepare e c s).symm x))
  rw [inverse_covariant,prepare_covariant e c t,transfer,comp_top,comp_bot]

theorem unique_phase (s t : ℝ) {U : Unitary}
    (h : Implements e (fun k => corrected c k s t) U) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, U x = z • evolution e c s t x :=
  Fock.phase h (covariance e c s t)

def vacuum (t : ℝ) := prepare e c t Fock.vacuumKet

theorem unit (t : ℝ) : ‖vacuum e c t‖ = 1 := by
  rw [vacuum,LinearIsometryEquiv.norm_map,Fock.unit]

theorem carries_vacuum (s t : ℝ) :
    evolution e c s t (vacuum e c s) = vacuum e c t := by
  change prepare e c t ((prepare e c s).symm (prepare e c s Fock.vacuumKet)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

#print axioms criterion
#print axioms implementable_iff
#print axioms raw_iff
#print axioms fixedRaw_iff
#print axioms covariance
#print axioms identity
#print axioms composition
#print axioms unique_phase
#print axioms unit
#print axioms carries_vacuum

end ADM.Quantum.HJ.Flow.DeSitter
