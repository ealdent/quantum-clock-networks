import TorusOrbitEnergyGauge

/-! # Twice applying flat gauge coercivity controls the actual lapse and shift -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a}
  {m n k : ℕ} {f g h : ChartState → R}


open TorusLapse (flatGauge)
open TorusInterpolation (gauge_component)

theorem GaugeEstimate.upgrade {b : Gauge u} (h : GaugeEstimate a b n) (w : Window u a)
    (hk : n+7 ≤ 13) : GaugeEstimate a b (n+6) := by
  have hs := pair_jets (A:=gaugeSource b) (B:=gaugeSource b) (h.source w hk) (h.source w hk)
  have hh (d : ChartState) (hd : d ∈ domain s a) :=
    gauge_component (traceGauge b d) (b.shift d) (gaugeSource b d) (b.zero d)
      (gauge_free b (w.inside _ hd))
  constructor
  · exact (traceGauge_uniform w b).interpolate (n:=n+7)
      (hs.mean.congr (fun d hd => (hh d hd 0).1)) (by omega) (by omega)
  intro j
  exact (shift_uniform w b j).interpolate (n:=n+7)
    (hs.mean.congr (fun d hd => (hh d hd j).2)) (by omega) (by omega)

theorem gauge_small (w : Window u a) (b : Gauge u) : GaugeEstimate a b 12 :=
  ((gauge_uniform w b).upgrade w (by decide)).upgrade w (by decide)

theorem lapse_small (w : Window u a) (b : Gauge u) :
    JetBound s a 12 (fun d => b.N d - (-4/c:ℝ) • (1:R)) := by
  apply (((gauge_small w b).1.scale (1/2)).scale (-4/c)).congr
  intro d _
  change _ = (-4/c:ℝ) • ((1:R) + (1/2:ℝ) • traceGauge b d) - _
  rw [smul_add,add_sub_cancel_left]

theorem speed_error (w : Window u a) (b : Gauge u) (i j : I) :
    JetBound s a 12 (fun d => b.speed d i j - (-4/c : ℝ) • freeDrift u d i j) := by
  have h := gauge_small w b
  have hh := ((gauge_uniform w b).upgrade w (by decide)).source w (by decide) i j
  have hs := lie_jets (A:=b.shift) (B:=fun _ => delta) h.2
    (fun i j => JetBound.const _) i j
  have hz := (((h.1.mul (JetBound.const (delta i j))).add hs).add (hh.mono (by decide)))
  apply hz.congr
  intro d _
  exact (congrFun (congrFun (speed_decomp b d) i) j).symm

#print axioms GaugeEstimate.upgrade
#print axioms gauge_small
#print axioms lapse_small
#print axioms speed_error
end ADM.Quantum.Osgood
