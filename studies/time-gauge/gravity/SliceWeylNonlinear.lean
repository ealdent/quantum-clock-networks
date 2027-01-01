import SliceWeylNonlinearDistance
import SliceWeylSix
import SliceWeylCorrectPlan
import TorusGravitonLag

/-! # Fixed free radiative encodings separate from the full clipped clock evolution -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Nonlinear
open Filter Set
open ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.AntiWick.Infinite (End)
open ADM.Quantum.Osgood.Pair (run run_norm run_zero run_diff Matched strong timeMeter reader_sa
  reader_norm signal_size)
open ADM.Quantum.Osgood.Pair.Sample (Hilbert signal signal_gap)
open ADM.Quantum.Osgood.Pair.Central (matrix_bound)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
variable {s c a ε δ h r t : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {K L : Set Hilbert} {x y : Hilbert}

open LatticeCharge (Site)
open ADM.Quantum.Osgood (clockU atPlanck siteFreq)
open ADM.Quantum.Osgood.Pair (scale phaseLag gain waveAngle)
open ADM.Quantum.Osgood.Pair.Central (Supported)
variable {v : Space} {K₀ : Set Space}

/-- Conformal parameter measured from the launch at log scale s. -/
def tau (s c t : ℝ) : ℝ := (-4/c) * Real.exp (-s) * (1 - Real.exp (-t))

theorem tau_continuous (s c : ℝ) : Continuous (tau s c) := by unfold tau; fun_prop

theorem tau_zero (s c : ℝ) : tau s c 0 = 0 := by simp [tau]

theorem tau_angle (s c t : ℝ) (i : Site) :
    tau s c t * siteFreq i = waveAngle (gain s c i) t := by
  unfold tau waveAngle gain
  ring

theorem tau_lag (s c t : ℝ) : 2 * tau s c t = phaseLag s c t := by
  unfold tau phaseLag scale
  ring

private theorem orbit_continuous {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {U : ℝ → ADM.Slice.Pair.Op E} (hU : GroupLaw U)
    (s c : ℝ) (J : E →ₗᵢ[ℂ] F) :
    Continuous (fun p : ℝ × E => J (U (tau s c p.1) p.2)) := by
  have hi : Continuous (fun p : ℝ × E => (tau s c p.1,p.2)) :=
    ((tau_continuous s c).comp continuous_fst).prodMk continuous_snd
  have hv : Continuous (fun p : ℝ × E => U (tau s c p.1) p.2) := hU.joint.comp hi
  exact J.continuous.comp hv

theorem encoded_compact (w : Window u a) (ρ : TorusQuantum.Width)
    (J : Space →ₗᵢ[ℂ] Hilbert) (hK : IsCompact K₀) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ v ∈ K₀, ‖v‖ = 1 → ∀ z : ℂ, ‖z‖ = 1 →
        |‖clockU (atPlanck β h) ρ w t (J v) -
          z • J (flow (tau s c t) v)‖ - Real.sqrt 2| < ε := by
  have hc := ((isCompact_Icc (a:=-a) (b:=a)).prod hK).image (orbit_continuous flow_law s c J)
  filter_upwards [compact_distance w ρ (hK.image J.continuous) hc hd he]
    with h hh β hm t ht ha v hv hu
  exact hh β hm t ht ha (J v) (mem_image_of_mem J hv) ((J.norm_map v).trans hu)
    (J (flow (tau s c t) v)) ⟨(t,v),⟨abs_le.mp ha,hv⟩,rfl⟩
    (by rw [J.norm_map,Line.flow_norm,hu])

theorem encoded_distance (w : Window u a) (ρ : TorusQuantum.Width)
    (J : Space →ₗᵢ[ℂ] Hilbert) (hv : ‖v‖ = 1) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
        |‖clockU (atPlanck β h) ρ w t (J v) -
          z • J (flow (tau s c t) v)‖ - Real.sqrt 2| < ε := by
  filter_upwards [encoded_compact w ρ J (isCompact_singleton (x:=v)) hd he]
    with h hh β hm t ht ha
  exact hh β hm t ht ha v (mem_singleton _) hv

theorem encoded_limit (w : Window u a) (ρ : TorusQuantum.Width)
    (J : Space →ₗᵢ[ℂ] Hilbert) (hv : ‖v‖ = 1) (hm : Matched s β)
    (ht : 0 < |t|) (ha : |t| ≤ a) {z : ℝ → ℂ} (hz : ∀ h, ‖z h‖ = 1) :
    Tendsto (fun h : ℝ => ‖clockU (atPlanck β h) ρ w t (J v) -
      z h • J (flow (tau s c t) v)‖) (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [encoded_distance w ρ J hv ht he] with h hh
  rw [Real.dist_eq]
  exact hh β hm t le_rfl ha _ (hz h)

theorem encoded_local (w : Window u a) (ρ : TorusQuantum.Width)
    (J : Space →ₗᵢ[ℂ] Hilbert) (S : Finset Site) (hv : ‖v‖ = 1) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      ∀ A : End, ‖A‖ ≤ 1 → Supported S A → ‖A (J (flow (tau s c t) v))‖ = 1 →
      ∀ z : ℂ, ‖z‖ = 1 →
        |‖clockU (atPlanck β h) ρ w t (J v) -
          z • A (J (flow (tau s c t) v))‖ - Real.sqrt 2| < ε := by
  have hc := ((isCompact_Icc (a:=-a) (b:=a)).prod
    (isCompact_singleton (x:=v))).image (orbit_continuous flow_law s c J)
  filter_upwards [local_distance w ρ (isCompact_singleton (x:=J v)) hc S hd he]
    with h hh β hm t ht ha
  exact hh β hm t ht ha (J v) (mem_singleton _) ((J.norm_map v).trans hv)
    (J (flow (tau s c t) v)) ⟨(t,v),⟨abs_le.mp ha,mem_singleton _⟩,rfl⟩

theorem six_distance (w : Window u a) (ρ : TorusQuantum.Width)
    (R : ℕ) (hv : ‖v‖ = 1) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
        |‖clockU (atPlanck β h) ρ w t (six.physical R v) -
          z • six.physical R (flow (tau s c t) v)‖ - Real.sqrt 2| < ε :=
  encoded_distance w ρ (six.physical R) hv hd he

theorem reference_distance (w : Window u a) (ρ : TorusQuantum.Width)
    (R : ℕ) (hv : ‖v‖ = 1) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
        |‖clockU (atPlanck β h) ρ w t (Reserve.Diagonal.reference.physical R v) -
          z • Reserve.Diagonal.reference.physical R (flow (tau s c t) v)‖ - Real.sqrt 2| < ε :=
  encoded_distance w ρ (Reserve.Diagonal.reference.physical R) hv hd he

#print axioms tau_angle
#print axioms tau_lag
#print axioms encoded_compact
#print axioms encoded_limit
#print axioms encoded_local
#print axioms six_distance
#print axioms reference_distance
end ADM.Slice.Tidal.Fock.Nonlinear
