import TorusCanonicalRotationSeat
import TorusCanonicalRotationUniform
import SliceWeylSix

/-! Finite letters and active rotations on the exact neutral carrier
encoding. The common phase is retained and the cutoffs are ordered. -/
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
variable {K : Set Fock.Space} {ε : ℝ}

theorem carrier_compact (s c a : ℝ) (J : Reserve E) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ A : Finset Site in atTop, ∀ x ∈ K, ∀ t, |t| ≤ a →
      ‖phase (E.fee R * elapsed s c t) • rotate (only A (wave s c t)) (J.physical R x).val -
        (J.physical R (Fock.flow (elapsed s c t) x)).val‖ < ε := by
  let T := |(-4/c)*Real.exp (-s)| * (1 + Real.exp a)
  have h := J.uniform_compact ((isCompact_Icc (a := -T) (b := T)).prod hK)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (half_pos he)] with R hR
  have hc : Continuous (fun x => (J.physical R x).val) :=
    continuous_subtype_val.comp (J.physical R).continuous
  filter_upwards [only_compact (hK.image hc) (half_pos he)] with A hA x hx t ht
  let τ := elapsed s c t
  have h₁ := hA _ (mem_image_of_mem _ hx) (wave s c t)
  have h₂ := hR (τ,x) ⟨abs_le.mp (elapsed_bound s c ht),hx⟩
  rw [dist_comm,dist_eq_norm] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (phase (E.fee R * elapsed s c t) • rotate (wave s c t) (J.physical R x).val) _).trans_lt
      ((add_lt_add ?_ ?_).trans_eq (add_halves _))
  · rw [← smul_sub,norm_smul,phase_norm,one_mul]
    exact h₁
  rw [rotate_physical]
  change ‖J.physical R (dynamics E R τ x) - J.physical R (Fock.flow τ x)‖ < _
  rw [← map_sub,LinearIsometry.norm_map]
  exact h₂

theorem six_compact (s c a : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ A : Finset Site in atTop, ∀ x ∈ K, ∀ t, |t| ≤ a →
      ‖phase (6 * (R:ℝ) * elapsed s c t) •
        rotate (only A (wave s c t)) (Fock.six.physical R x).val -
        (Fock.six.physical R (Fock.flow (elapsed s c t) x)).val‖ < ε :=
  carrier_compact s c a Fock.six hK he

theorem six_ket (s c t : ℝ) (R : ℕ) (μ : Multiset WaveMode)
    (hA : sites Fock.six R μ ⊆ A) :
    phase (6 * (R:ℝ) * elapsed s c t) • rotate (only A (wave s c t))
      (Fock.six.physical R (Fock.tower (basis WaveMode μ))).val =
      (Fock.six.physical R (dynamics Fock.sixPlan R (elapsed s c t)
        (Fock.tower (basis WaveMode μ)))).val :=
  rotate_carrier_free s c t Fock.six R μ hA

#print axioms carrier_compact
#print axioms six_compact
#print axioms six_ket
end ADM.Quantum.Osgood.Quadratic.Canonical
