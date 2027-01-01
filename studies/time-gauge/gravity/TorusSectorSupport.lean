import TorusDefect

/-! # Support defined by continuous invariant readings on the coherent integral -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

/-- A bounded, translation invariant continuous readout on raw physical labels. -/
structure Test where
  f : Labels → ℝ
  cont : Continuous f
  bounded : ∃ C, ∀ z, |f z| ≤ C
  inv : ∀ j, Invariant (component j) f

def Test.eval (F : Test) (ψ : ℝ → ↥neutral) (h : ℝ) := husimi (ψ h) h F.f

/-- The support is understood modulo translations. No center or pure limiting measure is chosen. -/
structure Supported (K : Set Labels) (ψ : ℝ → ↥neutral) : Prop where
  unit : ∀ h > 0, ‖ψ h‖ = 1
  upper : ∀ (F : Test) (m : ℝ), (∀ z ∈ K, F.f z ≤ m) →
    ∀ r > m, ∀ᶠ h in 𝓝[>] (0:ℝ), F.eval ψ h < r

theorem of_localized {α : Labels} (ha : α ∈ K) (hp : Localized α ψ) :
    Supported K ψ := by
  refine ⟨hp.unit,fun F m hu r hr => ?_⟩
  obtain ⟨_,hb⟩ := F.bounded
  exact (hp.husimi_limit F.f F.cont.measurable hb F.inv F.cont.continuousAt).eventually
    (gt_mem_nhds (lt_of_le_of_lt (hu α ha) hr))

theorem Supported.enlarge {L : Set Labels} (hp : Supported K ψ) (hKL : K ⊆ L) :
    Supported L ψ :=
  ⟨hp.unit,fun F m hF => hp.upper F m (fun z hz => hF z (hKL hz))⟩

theorem Test.integrable (F : Test) (x : ↥neutral) (h : ℝ) :
    Integrable (fun y => F.f (Real.sqrt h • y) * ‖analyze AllMode x.val y‖^2) (law AllMode) := by
  obtain ⟨_,hb⟩ := F.bounded
  exact diagonal_integrable _ (scaled_measurable F.cont.measurable h)
    (scaled_bound hb h) x.val

theorem Test.nonneg (F : Test) (hn : ∀ z, 0 ≤ F.f z)
    (ψ : ℝ → ↥neutral) (h : ℝ) : 0 ≤ F.eval ψ h :=
  integral_nonneg fun _ => mul_nonneg (hn _) (sq_nonneg _)

theorem Supported.zero (hp : Supported K ψ) (F : Test) (hn : ∀ z, 0 ≤ F.f z)
    (hz : ∀ z ∈ K, F.f z = 0) :
    Tendsto (F.eval ψ) (𝓝[>] 0) (𝓝 0) :=
  tendsto_order.2 ⟨fun _ h => Eventually.of_forall fun x => h.trans_le (F.nonneg hn ψ x),
    hp.upper F 0 (fun z hv => (hz z hv).le)⟩

#print axioms of_localized
#print axioms Supported.enlarge
#print axioms Test.integrable
#print axioms Supported.zero

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
