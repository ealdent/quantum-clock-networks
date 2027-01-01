import TorusMotionWindow
import TorusMotionFlow
import TorusRicci

/-! # Nonstationary Einstein clocks in the quantum propagation window -/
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

/-- A real launch. The time margin and inner shears are both certified. -/
structure Launch (u : Atlas s c) (a : ℝ) (j : Fin 5) (p T ε : ℝ) (γ : ℝ → Input) : Prop where
  nonzero : p ≠ 0
  duration : 0 < T
  clock : Clock u j p ε γ
  segment : Segment u a T ε γ

theorem launch (w : Window u a) (j : Fin 5) (hδ : 0 < δ) :
    ∃ p T ε γ, |p| < δ ∧ Launch u a j p T ε γ := by
  have h : Continuous (fun r => ‖(datum s j r).2‖) := by unfold datum; fun_prop
  have hn : ∀ᶠ r in 𝓝 (0:ℝ), ‖(datum s j r).2‖ < a/4 :=
    (h.continuousAt (x:=0)).eventually (p:=fun r => r < a/4)
      (gt_mem_nhds (by simpa using (div_pos w.pos (by norm_num : (0:ℝ)<4))))
  obtain ⟨D,hd,hD⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨p,ε,γ,hp,hs,hc⟩ := clock_exists u j (lt_min hδ hd)
  have hb := hD (show p ∈ Metric.ball (0:ℝ) D by simpa [Metric.mem_ball,Real.dist_eq] using
    (lt_min_iff.mp hs).2)
  obtain ⟨T,hT,hq⟩ := positive_segment hc.toTrajectory (by rw [datum_eq]) hb
  exact ⟨p,T,ε,γ,(lt_min_iff.mp hs).1,hp,hT,hc,hq⟩

theorem Launch.inside (q : Launch u a j p T ε γ) (ht : |t| ≤ T) : t ∈ Ioo (-ε) ε :=
  abs_lt.mp (ht.trans_lt q.segment.margin)

theorem Launch.geometry (q : Launch u a j p T ε γ) (b : Gauge u) (ht : |t| ≤ T) (x : Point) :
    (∀ i k, ric (components b γ) (dual b γ) i k (t,x) = (3*c^2/16)*components b γ i k (t,x)) ∧
    (∃ i j k l, tidal b γ (t,x) i j k l ≠ 0) ∧
    clockValue u (γ t) x - clockValue u (γ 0) x = proper b γ t :=
  ⟨ricci_eq q.clock.toTrajectory b (q.inside ht) x,tidal_ne q.clock b (q.inside ht) x,
    elapsed q.clock b (q.inside ht) x⟩

theorem Launch.distance (q : Launch u a j p T ε γ) (b : Gauge u)
    (hr : |t'| ≤ T) (ht : |t| ≤ T) (hlt : t' < t) :
    IsGreatest (durations b γ ε t' t) (proper b γ t - proper b γ t') := by
  rw [← elapsed_between q.clock b (q.inside hr) (q.inside ht) 0]
  exact maximum q.clock b (q.inside hr) (q.inside ht) hlt 0 0

#print axioms launch
#print axioms Launch.inside
#print axioms Launch.geometry
#print axioms Launch.distance

end ADM.Quantum.Motion
