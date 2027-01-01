import SliceBranchStrict
import SliceBranchFaithful
import SliceMultiVacuum

/-! # Every nontrivial event fails the same exact closure experiment -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState)
variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
open Sample.Binary (weights site)
variable {h : ℝ} {n : ℕ} (b : Gauge u) (ρ : TorusQuantum.Width)
open Sample.Binary (inclined response coord response_coord metric_of_response)
theorem strict (a : ℝ) (j : Fin 5) (p₁ p₂ h : ℝ) :
    Faithful.Strict (meter a ρ j p₁ p₂ h) :=
  fun _ hv => meter_strict a ρ j p₁ p₂ h hv

theorem no_exact_bin (a : ℝ) (j : Fin 5) (p₁ p₂ h : ℝ)
    {T : Finset (Fin (n+1))} (hy : T.Nonempty) (hz : Tᶜ.Nonempty)
    {v : ↥neutral} (hv : v ≠ 0) :
    let B := Sample.event (meter a ρ j p₁ p₂ h) n T
    0 < Sample.ev v B ∧ Sample.ev v B < ‖v‖^2 ∧ 0 < Sample.ev v (B-B*B) ∧ (B-B*B) v ≠ 0 := by
  have ha := hermitian a ρ j p₁ p₂ h
  have hc := contraction a ρ j p₁ p₂ h
  have hs := strict ρ a j p₁ p₂ h
  have he := Faithful.event_defect_pos ha hc hs hy hz hv
  rw [sq] at he
  exact ⟨Faithful.event_pos ha hc hs hy hv,Faithful.event_lt ha hc hs hz hv,he,
    Faithful.apply_ne he⟩

/-- Pick the geometry and one of three pulse axes before choosing the
detector, event, scale or nonzero input vector. -/
theorem common_probe (hs : Distinct.Separated q₁ q₂) (ht : t ≠ 0)
    (hm : |t| ≤ min T₁ T₂) :
    let F := Multi.vacuum q₁ q₂ b
    ∃ᶠ L in 𝓝 (jet (horizontal t) 0).2,
      ((t,0),L) ∈ Multi.common F ∧
      Connected (Multi.chart F false) site (horizontal 0) (inclined ((t,0),L)) ∧
      ∃ i, ∀ (ρ : TorusQuantum.Width) (h : ℝ), h ≠ 0 →
        ∀ (n : ℕ) (T : Finset (Fin (n+1))), T.Nonempty → Tᶜ.Nonempty →
        ∀ v : ↥neutral, v ≠ 0 →
          Multi.Witness F false (Sample.event (meter a ρ j p₁ p₂ h) n T) h v ((t,0),L) i := by
  intro F
  let z := jet (horizontal t) 0
  have hz : z ∈ Multi.common F := Multi.horizontal_mem q₁ q₂ b hm 0
  have hn := Multi.nearby_tilts (Multi.chart F false) hz
  have ho : ∀ᶠ L in 𝓝 z.2, (z.1,L) ∈ Multi.common F :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually
      ((Multi.chart F false).isOpen.eventually_mem hz)
  have h₀ := Multi.horizontal_connected q₁ q₂ b false
    (show |(0:ℝ)| ≤ min T₁ T₂ by rw [abs_zero]; exact (abs_nonneg t).trans hm) hm site
  intro hbad
  apply Multi.metric_ne_both q₁ q₂ b b hs 0 0 ht hm
  apply metric_of_response (f:=F false) (g:=F true) (z:=z) (hz false) (hz true)
  filter_upwards [hbad,hn,ho] with L hl hL hgood
  apply response_coord
  intro i
  by_contra hi
  unfold z at hL
  rw [Multi.inclined_horizontal] at hL
  apply hl
  refine ⟨hgood,.trans _ _ _ h₀ hL,i,?_⟩
  intro ρ h hh n T hy hz' v hv
  exact Multi.witness_at F false _ hh
    (no_exact_bin ρ a j p₁ p₂ h hy hz' hv).2.2.2 hgood hi
#print axioms strict
#print axioms no_exact_bin
#print axioms common_probe

end Branch

end ADM.Slice
