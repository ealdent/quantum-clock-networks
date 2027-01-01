import SliceRodCalibrateDecoder
import SliceRodCalibrateUniform

/-! # Self-calibration of a pair of rod readings -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball weaken)
open TorusAtlas.Clip (Labels Window)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral AllMode)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector Propagates packetState UniformZero)
open Osgood.Pair
open Motion.Moving (gain gain_pos gain_cap Segment Corresponds Speed LocalBounds)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}
variable {us : Atlas s (-4*H)}

open scoped NNReal
variable {Γ : Developments} {C L R : ℝ}

def measurement (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window us a) (h : ℝ) :=
  Joint.meter (Joint.grid h) (kMeter β ρ w) (sensor β ρ w) h

theorem measurement_valid (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window us a)
    (h : ℝ) : Sample.IsPOVM (measurement β ρ w h) :=
  Joint.povm _ _ _ _

/-- The same grid and table for every eligible launch. Uniformity in signed time
holds for each fixed launch and each of its localized input families. -/
def Both (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window us a)
    (D : ℝ × ℝ → ℝ × ℝ) (R b : ℝ) (γ : ℝ → TorusAtlas.State) :=
  ∀ ψ : ℝ → ↥neutral, Localized (Motion.label β ρ γ 0) ψ →
    ∀ η : ℝ, 0 < η → UniformZero (𝓝[>] 0) R (fun h t =>
      ∑ i ∈ Joint.bad (Joint.grid h) D (|b|,t) η,
        Sample.ev (packetState β ρ w ψ h t) (measurement β ρ w h i))

theorem both_of_calibrated {w : Window us a} (q : Segment us a R ε γ)
    (hc : Corresponds w R ε γ) {D : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0}
    (hd : LipschitzWith K D) {b : ℝ}
    (he : ∀ t, |t| ≤ R → D (kSignal β ρ w γ t,signal β ρ w γ t) = (b,t)) :
    Both β ρ w D R b γ := by
  obtain ⟨_,_,hprop⟩ := hc β ρ
  intro ψ hψ η hη
  refine Joint.uniform (hprop ψ hψ) (kMeter_cap β ρ w) (sensor_cap β ρ w)
    (kMeter_cont β ρ w) (sensor_cont β ρ w) hd (truth:=fun t => (b,t)) ?_ η hη
  intro t ht
  rw [sensor_label _ _ _ q ht,kMeter_label _ _ _ q ht]
  exact he t ht

/-- The family only needs joint C¹ regularity at the central launch.
Smoothness of individual developments and the velocity bound are exactly
the separate propagation inputs. No common bound on the velocities is needed. -/
theorem self_calibration (h : LocalBounds us a C L) (hT : 0 < T)
    (hc : ContDiffAt ℝ 1 (Function.uncurry Γ) (p,0))
    (hi : ∀ᶠ b in 𝓝 p, Γ b 0 = Stripe.data s H b)
    (hq : ∀ᶠ b in 𝓝 p, Segment us a T ε (Γ b) ∧ ∃ V, Speed us T (Γ b) V)
    (hp : Stripe.SmallWave p) (hn : p ≠ 0) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    (∀ hbar, Sample.IsPOVM (measurement β ρ h.window hbar)) ∧
    ∃ (D : ℝ × ℝ → ℝ × ℝ) (K : ℝ≥0) (R : ℝ), LipschitzWith K D ∧
      0 < R ∧ R ≤ T ∧ R < |p| ∧
      ∀ b : ℝ, |b-p| ≤ R →
        (∀ t, |t| ≤ R → D (channels β ρ h.window Γ (b,t)) = (b,t)) ∧
        Corresponds h.window T ε (Γ b) ∧
        (∃ ψ, Initialized (Motion.label β ρ (Γ b) 0) ψ) ∧
        Both β ρ h.window D R b (Γ b) := by
  obtain ⟨D,K,hd,he⟩ := decoder β ρ h.window hq.self_of_nhds.1 hc hi hp hn
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  obtain ⟨r',hrp,hq'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hi.and hq)
  let R := min (min T (|p| / 2)) (min r r')
  have hR : 0 < R := lt_min (lt_min hT (half_pos (abs_pos.mpr hn))) (lt_min hr hrp)
  have hRT : R ≤ T := (min_le_left _ _).trans (min_le_left _ _)
  have hRP : R < |p| := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self (abs_pos.mpr hn))
  refine ⟨measurement_valid _ _ _,D,K,R,hd,hR,hRT,hRP,?_⟩
  intro b hb
  have hb' : b ∈ Metric.closedBall p r' := by
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hi',q,V,hv⟩ := hq' hb'
  have hinv (t : ℝ) (ht : |t| ≤ R) : D (channels β ρ h.window Γ (b,t)) = (b,t) := by
    apply hr'
    rw [Metric.mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    dsimp only
    rw [sub_zero]
    exact (max_le hb ht).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h0 : LatticeExact.Vacuum (-4*H) (us.z (Γ b 0)) (us.W (Γ b 0)) := by
    have hbase := (q.solution _ (q.in_time q.zero)).1
    rw [hi'] at hbase ⊢
    exact Stripe.vacuum hbase
  obtain ⟨ψ,hiψ,_⟩ := q.prepared h.window h.one h.control (q.transport h hv) h0 β ρ
  have qr := q.restrict hR.le hRT
  exact ⟨hinv,q.corresponds h hv,⟨ψ,hiψ⟩,
    both_of_calibrated qr (qr.corresponds h (hv.restrict hRT)) hd hinv⟩

#print axioms measurement_valid
#print axioms both_of_calibrated
#print axioms self_calibration
end ADM.Slice.Rod.StripeClock
