import TorusCanonicalConventionBounded
import TorusCanonicalRadiationRead

/-! # The same phase conversion before and after physical readout -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Convention
open scoped Real Topology ComplexConjugate InnerProductSpace Classical
open ADM.Quantum.TensorForm (Forward forward_iff forward_ne)
open ADM.Quantum.AntiWick (basis)
open ADM.Slice.WaveSharp (Momentum phase phase_add phase_norm phase_neg)
open ADM.Slice.WaveSharp.Particles (rot rot_apply rot_add rot_zero turn)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

open Filter Set
open ADM.Quantum.Osgood.Quadratic
open ADM.Quantum.AntiWick.Infinite (ket)

variable {E : Fock.Lift.Scheme} {ε C : ℝ} {K : Set Space}

/-- Phase the payload only. No convention-dependent phase is attached
to the additional quanta of the reserve. -/
theorem V_physical_ket (J : Fock.Lift.Reserve E) (R : ℕ) (μ : Multiset WaveMode) :
    J.physical R (V (tower (basis WaveMode μ))) =
      (μ.map fun i => factor i.2).prod •
        ket (Canonical.occupation J R μ) (Canonical.occupation_charge J R μ) := by
  rw [V_ket,map_smul,Canonical.physical_ket]

theorem convert_radiate (r : ℝ) (B : Space →L[ℂ] Space) (x : Space) :
    Canonical.radiate r (convert B) (V x) = V (Canonical.radiate r B x) := by
  rw [Canonical.radiate_apply,Canonical.radiate_apply,← V_flow,convert_apply,V_flow]

theorem convert_radiation (s c t : ℝ) (B : Space →L[ℂ] Space) (x : Space) :
    Canonical.radiation s c t (convert B) (V x) = V (Canonical.radiation s c t B x) :=
  convert_radiate _ _ _

/-- Geometric input and output compared in the same fixed chart convention. -/
theorem observation_family {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {B : T → Space →L[ℂ] Space} (s c a : ℝ) (J : Fock.Lift.Reserve E)
    (hb : ∀ i, ‖B i‖ ≤ C) (hc : ∀ x, Continuous (fun i => B i x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ rl : ℕ × Finset (Multiset WaveMode) in atTop, ∀ x ∈ K,
      ∀ t, |t| ≤ a → ∀ i,
        ‖Canonical.observe (Canonical.light s c t)
            (Canonical.carrierOp J rl.1 rl.2 (convert (B i))).val (J.physical rl.1 (V x)) -
          J.physical rl.1 (V (Canonical.radiation s c t (B i) x))‖ < ε := by
  have hb' (i : T) : ‖convert (B i)‖ ≤ C := (convert_norm _).trans_le (hb i)
  filter_upwards [Canonical.radiation_family s c a J hb' (convert_continuous hc)
    (hK.image V.continuous) he] with rl hrl x hx t ht i
  rw [← convert_radiation]
  exact hrl _ (mem_image_of_mem _ hx) t ht i

#print axioms V_physical_ket
#print axioms convert_radiation
#print axioms observation_family

end ADM.Slice.Tidal.Fock.Convention
