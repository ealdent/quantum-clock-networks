import GowdyVolumeConcentrationUnwrap

/-! # A pure kernel determines a unique limiting clock displacement -/
noncomputable section
namespace ADM.Gowdy.VolumeConcentration
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeInfluence VolumePhase
open scoped InnerProductSpace ComplexConjugate
variable {s t h : ℝ}

open VolumeKernel
open Weyl (phase)
variable {G : ℕ → Kernel} {g : Kernel} {S : ℕ → ℝ → ℝ}

theorem unwrap_path (hg : Converges G g)
    (hb : ∀ t, ∃ B, ∀ᶠ n in atTop, |S n t| ≤ B)
    (he : ∀ t p q, Tendsto (fun n => ‖G n t p q - phase ((q-p)*S n t)‖)
        atTop (𝓝 0)) :
    ∃ d, (∀ t, Tendsto (fun n => S n t) atTop (𝓝 (d t))) ∧ Pure g d := by
  have ht (t p q : ℝ) :
      Tendsto (fun n => phase ((q-p)*S n t)) atTop (𝓝 (g t p q)) := by
    have hne := tendsto_zero_iff_norm_tendsto_zero.mpr (he t p q)
    have hc := (hg.point t p q).sub hne
    simpa only [sub_zero,sub_sub_cancel] using hc
  have hx (t : ℝ) : ∃ c, Tendsto (fun n => S n t) atTop (𝓝 c) ∧
      ∀ p, phase (p*c) = g t 0 p := by
    obtain ⟨B,hB⟩ := hb t
    exact unwrap hB (fun p => by simpa only [sub_zero] using ht t 0 p)
  choose d hd _ using hx
  refine ⟨d,hd,fun t p q => ?_⟩
  exact tendsto_nhds_unique (ht t p q)
    (Weyl.phase_cont.continuousAt.tendsto.comp ((hd t).const_mul (q-p)))

theorem Pure.shift {d : ℝ → ℝ} (hp : Pure g d) (a b : ℝ) :
    VolumeKernel.Shift g a b (d b - d a) := by
  intro p _ q _
  rw [hp b,hp a,← Weyl.phase_add]
  congr 1
  ring

#print axioms unwrap_path
#print axioms Pure.shift

end ADM.Gowdy.VolumeConcentration
