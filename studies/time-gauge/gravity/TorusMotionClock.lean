import TorusMotionDuration

/-! # A quantum readout of the time between Einstein slices -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}

open TorusAtlas (Gauge gauge_exists atlas_exists)
open TorusAtlas.Homogeneous (Trajectory Clock signal proper datum datum_eq clock_exists)
open TorusAtlas.Homogeneous.Einstein
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Localized)
open Osgood Osgood.Pair
variable {j : Fin 5} {T ε η δ p t t' h : ℝ} {γ : ℝ → Input} {n : ℕ}
  {w : Window u a} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

open Readout (measurement report)

theorem Launch.finite (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (hp : Localized (label β ρ γ 0) ψ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ (∀ h, Sample.IsPOVM (measurement a ρ j h n)) ∧
      (∀ k, |report u a T γ j n k| ≤ T) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ T → ∀ b : Gauge u,
        misses u a T γ j ρ h n (packetState β ρ w ψ h t) b t η < δ := by
  obtain ⟨n,hn,hm,hl,he⟩ := Readout.finite_clock q.segment w hb hp q.clock q.segment.margin
    (precision_pos u.branch hη) hδ
  refine ⟨n,hn,hm,hl,?_⟩
  filter_upwards [he] with h hh t ht b
  exact (q.compare b _ ht).trans_lt (hh t ht)

theorem Launch.consistent (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (hp : Localized (label β ρ γ 0) ψ) {N : ℝ → ℕ}
    (hN : Tendsto N (𝓝[>] (0:ℝ)) atTop) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ T → ∀ b : Gauge u,
      misses u a T γ j ρ h (N h) (packetState β ρ w ψ h t) b t η < δ := by
  have he := Readout.consistency q.segment w hb hp q.clock q.segment.margin hN
    (precision_pos u.branch hη)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp he δ hδ] with h hh t ht b
  refine (q.compare b _ ht).trans_lt ?_
  have hx := hh t (abs_le.mp ht)
  rw [dist_comm,Real.dist_eq,sub_zero] at hx
  exact (le_abs_self _).trans_lt hx

/-- The same window supports every small shear clock direction. The packet
is a normalized neutral state and the measurement is finite at each h.
There is no Fourier projection of the quantum evolution. -/
theorem einstein_readout (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ (u : Atlas s c) (a : ℝ) (w : Window u a), WaveBounds u a ∧ Nonempty (Gauge u) ∧
      ∀ j : Fin 5, ∀ d : ℝ, 0 < d →
        ∃ (p T ε : ℝ) (γ : ℝ → Input) (q : Launch u a j p T ε γ), |p| < d ∧
          ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width),
            Localized (label β ρ γ 0) (q.segment.packet β ρ) ∧
            (∀ h, Sample.IsPOVM (measurement a ρ j h (Sample.resolution h))) ∧
            ∀ η > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
              ∀ t : ℝ, |t| ≤ T → ∀ b : Gauge u,
                misses u a T γ j ρ h (Sample.resolution h)
                  (packetState β ρ w (q.segment.packet β ρ) h t) b t η < δ := by
  obtain ⟨u⟩ := atlas_exists s hc
  obtain ⟨a,w,hb⟩ := valid_window u
  refine ⟨u,a,w,hb,gauge_exists u,?_⟩
  intro j d hd
  obtain ⟨p,T,ε,γ,hp,q⟩ := launch w j hd
  exact ⟨p,T,ε,γ,q,hp,fun β ρ => ⟨q.segment.localized β ρ,
    fun _ => Readout.povm _ _ _ _ _,fun _ hη _ hδ =>
      q.consistent w hb (q.segment.localized β ρ) Sample.resolution_limit hη hδ⟩⟩

#print axioms Launch.finite
#print axioms Launch.consistent
#print axioms einstein_readout

end ADM.Quantum.Motion
