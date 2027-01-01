import TorusOrbitFlowSaturate

/-! # Bounded quantum measurements realizing a classical cylinder on a neighborhood -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open AntiWick.Infinite
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}

open TorusAtlas (State shearUnit)
open TorusAtlas.Clip (single single_le identity_on ProfileReduction)
open scoped ContDiff
variable {x p : ℝ → Coord} {g : Fin 5} {t r : ℝ}

open TorusAtlas.Clip (factor factor_pos factor_smooth radial_le)
variable {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℝ}

theorem bounded_cylinder (hf : ContDiff ℝ 2 f) (hr : 0 < r) :
    ∃ H : Probe κ, BddTwo H ∧ ∀ z, H.value z = f (saturate r z) := by
  have hk := isCompact_closedBall (0 : κ → ℂ) r
  obtain ⟨m,hm⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
  let A : Probe κ :=
    ⟨f ∘ saturate r,(hf.comp (saturate_smooth r)).continuous.measurable,m,
      fun z => by simpa only [Real.norm_eq_abs] using hm _ (saturate_bound hr z)⟩
  obtain ⟨C,hC⟩ := saturate_cap (κ:=κ) hr
  obtain ⟨D,hD⟩ := JetCap.compact (f:=f) hk (fun _ _ => hf.contDiffAt)
  have hg := (JetCap.clm Complex.ofRealCLM).comp (hD.chain hC (saturate_bound hr))
  exact ⟨A,JetCap.probe hg,fun _ => rfl⟩

/-- Bounded equivariant replacement on an arbitrarily large finite block.
The original classical observable has no growth condition. -/
theorem local_cylinder {f : (Mode R → ℂ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ i, Invariant (AntiWick.Infinite.component i ∘ embed R) f) (hr : 0 < r) :
    ∃ (H : Probe (Mode R)) (B : Detector), BddTwo H ∧
      B.Lifts (embed R) H ∧ ∀ z, ‖z‖ < r/2 → H.value z = f z := by
  obtain ⟨A,hA,hf'⟩ := bounded_cylinder hf hr
  have he : ∀ i, Invariant (AntiWick.Infinite.component i) (A.extend (embed R)).value := by
    intro i l z
    change A.value (turn (AntiWick.Infinite.component i ∘ embed R) l (z ∘ embed R)) = A.value _
    rw [hf',saturate_turn,hi i,hf']
  exact ⟨A,⟨A.extend (embed R),he⟩,hA,fun _ => rfl,
    fun z hz => (hf' z).trans (congrArg f (saturate_eq hr hz))⟩

#print axioms local_cylinder
end ADM.Quantum.Osgood
