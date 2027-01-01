import TorusOrbitEnergyBend

/-! # The exact gauge equation split into transverse and complementary parts -/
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


open TorusMetric (drift)
open TorusLapse (flatGauge physical_eq)
open TorusAtlas (param)

def traceGauge (b : Gauge u) (d : ChartState) := b.f (param s u.t (weaken d))

def gaugeSource (b : Gauge u) (d : ChartState) :=
  (-4/c : ℝ) • (drift d.1 (u.core d) (u.P d) - freeDrift u d) +
    traceGauge b d • (u.X d + (-2/c:ℝ) • drift d.1 (u.core d) (u.P d)) +
    lie chart (b.shift d) (u.X d)

theorem speed_decomp (b : Gauge u) (d : ChartState) :
    b.speed d - (-4/c:ℝ) • freeDrift u d =
      flatGauge (traceGauge b d) (b.shift d) + gaugeSource b d := by
  unfold Gauge.speed TorusAtlas.residual
  change TorusLapse.lapse c (traceGauge b d) • _ + _ - _ - _ = _
  rw [physical_eq u.branch,flatGauge,gaugeSource,smul_sub]
  unfold LatticeGauge.strain
  abel

theorem gauge_free (b : Gauge u) {d : ChartState} (hd : Ball s u.t d) :
    LatticeAtlas.Free (flatGauge (traceGauge b d) (b.shift d) + gaugeSource b d) := by
  rw [← speed_decomp,sub_eq_add_neg]
  have he : -((-4/c:ℝ) • freeDrift u d) = (-(-4/c):ℝ) • freeDrift u d := by
    funext i j
    apply TorusSpace.eval_ext
    intro x
    simp only [Pi.neg_apply,Pi.smul_apply,map_smul,map_neg,smul_eq_mul,neg_mul]
  rw [he]
  exact (b.isFree hd).add ((freeDrift_free u d).scale _)

theorem traceGauge_uniform (w : Window u a) (b : Gauge u) :
    JetBound s a 0 (traceGauge b) :=
  JetBound.weak (f:=fun y => b.f (param s u.t y)) w fun _ hd x =>
    (u.analytic_record b.cost.scalar hd x).analyticAt

def GaugeEstimate (a : ℝ) (b : Gauge u) (n : ℕ) :=
  JetBound s a n (traceGauge b) ∧ ∀ j, JetBound s a n (fun d => b.shift d j)

theorem gauge_uniform (w : Window u a) (b : Gauge u) : GaugeEstimate a b 0 :=
  ⟨traceGauge_uniform w b,shift_uniform w b⟩

theorem lie_jets {A : ChartState → Vec R} {B : ChartState → Tensor R}
    (hA : ∀ i, JetBound s a m (fun d => A d i))
    (hB : ∀ i j, JetBound s a n (fun d => B d i j)) (i j : I) :
    JetBound s a (m+n) (fun d => lie chart (A d) (B d) i j) := by
  unfold lie
  refine JetBound.sum _ fun k _ => ?_
  have h₁ := (hB k j).mul ((hA k).d i)
  have h₂ := (hB i k).mul ((hA k).d j)
  rw [Nat.add_comm] at h₁ h₂
  exact (((hA k).mul ((hB i j).d k)).add h₁).add h₂

theorem GaugeEstimate.source {b : Gauge u} (h : GaugeEstimate a b n) (w : Window u a)
    (hk : n+7 ≤ 13) (i j : I) : JetBound s a (n+7) (fun d => gaugeSource b d i j) := by
  simp only [gaugeSource,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  exact ((((drift_error w i j).mono hk).scale (-4/c)).add
    (h.1.mul ((X_small w i j).add ((drift_small w i j).scale (-2/c))))).add
      (lie_jets (A:=b.shift) (B:=u.X) h.2 (X_small w) i j)

#print axioms speed_decomp
#print axioms gauge_free
#print axioms GaugeEstimate.source
end ADM.Quantum.Osgood
