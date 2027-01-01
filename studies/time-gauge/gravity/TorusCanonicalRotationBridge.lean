import TorusCanonicalRotationLetter
import TorusCanonicalRotationLift

/-! Removing the common phase on physical carrier transitions. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {i : Site} {j : AllMode} {μ : AllOcc} {x : Space} {θ φ : Site → ℝ}
  {s c t : ℝ} {A : Finset Site}
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (toAmbient incl slots allSlots WaveMode total)
open ADM.Slice.Tidal.Fock.Lift (Scheme Reserve dynamics)
open ADM.Slice.WaveSharp (phase phase_norm phase_add)
variable {E : Scheme}
open Fock.Lift (relative)
variable {ε : ℝ}

theorem carrier_gap (s c a : ℝ) (J : Reserve E) (μ ν : Multiset WaveMode)
    (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ t, |t| ≤ a →
      ‖phase ((relative E R (slots μ) - relative E R (slots ν)) * elapsed s c t) -
        phase ((total (slots μ) - total (slots ν)) * elapsed s c t)‖ < ε := by
  let f := fun (ω : Fock.Occ → ℝ) (t : ℝ) =>
    phase ((ω (slots μ) - ω (slots ν)) * elapsed s c t)
  have hf : Continuous (fun p : (Fock.Occ → ℝ) × ℝ => f p.1 p.2) := by
    dsimp only [f,phase,elapsed]
    fun_prop
  have h := J.uniform_eval (isCompact_Icc (a := -a) (b := a)) f hf
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ he] with R hR t ht
  have h₀ := hR t (abs_le.mp ht)
  rwa [dist_comm,dist_eq_norm] at h₀

/-- Any common scalar phase cancels. U is only required to implement
the indicated free rotation on neutral vectors. -/
theorem carrier_exact (s c t : ℝ) (J : Reserve E) (R : ℕ)
    (μ ν : Multiset WaveMode) (hμ : sites J R μ ⊆ A) (hν : sites J R ν ⊆ A)
    (U : ↥neutral → ↥neutral) (z : ℂ)
    (hU : ∀ x : ↥neutral, (U x).val = z • rotate (only A (wave s c t)) x.val)
    (x : ↥neutral) :
    let L := letter (occupation_inside J R μ hμ) (occupation_inside J R ν hν)
      (occupation_charge J R μ) (occupation_charge J R ν)
    L (U x) = phase ((relative E R (slots μ) - relative E R (slots ν)) * elapsed s c t) •
      U (L x) := by
  let θ := only A (wave s c t)
  let y : ↥neutral := ⟨rotate θ x.val,((rotate_admissible θ).charge x.val).mpr x.property⟩
  have hy : U x = z • y := Subtype.ext (hU x)
  have h := carrier_letter s c t J R μ ν hμ hν (x:=x) (y:=y) rfl
  dsimp only at h ⊢
  apply Subtype.ext
  rw [hy,map_smul,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,h,hU,smul_comm]

/-- A common active set suffices for the exact encoded transition. The
remaining error is uniform on the full unit ball and the clock window. -/
theorem carrier_comparison (s c a : ℝ) (J : Reserve E) (μ ν : Multiset WaveMode)
    (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ A : Finset Site, ∀ hμ : sites J R μ ⊆ A, ∀ hν : sites J R ν ⊆ A,
      let L := letter (occupation_inside J R μ hμ) (occupation_inside J R ν hν)
        (occupation_charge J R μ) (occupation_charge J R ν)
      ∀ t, |t| ≤ a → ∀ (U : ↥neutral ≃ₗᵢ[ℂ] ↥neutral) (z : ℂ),
        (∀ x : ↥neutral, (U x).val = z • rotate (only A (wave s c t)) x.val) →
        ∀ x : ↥neutral, ‖L (U x) - phase ((total (slots μ) - total (slots ν)) * elapsed s c t) •
          U (L x)‖ ≤ ε * ‖x‖ := by
  filter_upwards [carrier_gap s c a J μ ν he] with R hR A hμ hν L t ht U z hU x
  have heq := carrier_exact s c t J R μ ν hμ hν U z hU x
  have hn : ‖L x‖ ≤ ‖x‖ :=
    (L.le_of_opNorm_le (letter_norm _ _ _ _).le x).trans_eq (one_mul _)
  dsimp only [L] at heq ⊢
  rw [heq,← sub_smul,norm_smul,LinearIsometryEquiv.norm_map]
  exact mul_le_mul (hR t ht).le hn (norm_nonneg _) he.le

#print axioms carrier_gap
#print axioms carrier_exact
#print axioms carrier_comparison
#print axioms six_compact
end ADM.Quantum.Osgood.Quadratic.Canonical
