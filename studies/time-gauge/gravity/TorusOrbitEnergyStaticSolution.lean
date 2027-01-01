import TorusOrbitEnergyStaticSource

/-! # Quadratic-order control of the implicit lapse and shift -/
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
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {m n k : ℕ} {f g h : ChartState → R}
open LatticeChart (scalarEq vectorEq)
open LatticeLift (kin flux pair_rate flux_left flux_scale_right)
open TorusMetric (normal bend drift)

theorem gauge_half (M : Margin u a e) (b : Gauge u) :
    HalfJet s a 12 (fun d => traceGauge b (offset e d)) ∧
    ∀ j, HalfJet s a 12 (fun d => b.shift (offset e d) j) := by
  let F := fun d => traceGauge b (offset e d)
  let X := fun d => b.shift (offset e d)
  let Y := halfSource b e
  have hc (d : ChartState) (hd : d ∈ domain s a) (j : I) :=
    offset_estimate (M.inside (middle_mem hd)) (halfStep F d) (X (middle d) - (1/2:ℝ) • X d)
      (Y d) (fun i => by simp only [X,Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,
        b.zero,smul_zero,sub_zero]) (halfSource_free M b hd) j
  have h := ((pair_jets (A:=Y) (B:=Y) (halfSource_small M b) (halfSource_small M b)).scale 3).mean
  have aux (g : ChartState → R) (hg : Fine s a 29 g)
      (he : ∀ d ∈ domain s a, avg (halfStep g d * halfStep g d) ≤ avg ((3:ℝ) • pair (Y d) (Y d))) :
      HalfJet s a 12 g := by
    have h₁ := hg.seven (by decide)
    have h₀ := h₁.mono (show 0 ≤ 7 by decide)
    refine ⟨h₁,?_⟩
    apply ((h₀.ray (t:=1/2) (by norm_num)).sub (h₀.scale (1/2))).interpolate
      (n:=13) _ (by decide) (by decide)
    exact h.congr he
  exact ⟨aux F (offset_gauge M b).1 (fun d hd => (hc d hd 0).1),
    fun j => aux (fun d => X d j) ((offset_gauge M b).2 j) (fun d hd => (hc d hd j).2)⟩

theorem offset_N_taylor (M : Margin u a e) (b : Gauge u) :
    TaylorJet s a (fun d => b.N (offset e d)) := by
  have hf := (gauge_half M b).1.taylor (by decide)
  apply ((TaylorJet.const ((-4/c:ℝ) • (1:R))).add (hf.scale (-2/c))).congr
  intro d _
  change _ = TorusLapse.lapse c (traceGauge b (offset e d))
  rw [TorusLapse.lapse,smul_add,smul_smul,show (-4/c:ℝ)*(1/2)=-2/c by ring]

theorem taylor_lie {A : ChartState → Vec R} {B : ChartState → Tensor R}
    (hA : ∀ i, TaylorJet s a (fun d => A d i))
    (hB : ∀ i j, TaylorJet s a (fun d => B d i j)) (i j : I) :
    TaylorJet s a (fun d => lie chart (A d) (B d) i j) := by
  unfold lie
  simp only [Fin.sum_univ_three]
  have h (k : I) := (((hA k).mul ((hB i j).d k)).add
    ((hB k j).mul ((hA k).d i))).add ((hB i k).mul ((hA k).d j))
  exact ((h 0).add (h 1)).add (h 2)

theorem offset_speed (M : Margin u a e) (b : Gauge u) (i j : I) :
    TaylorJet s a (fun d => b.speed (offset e d) i j) := by
  let X := fun d => b.shift (offset e d)
  let H := fun d => u.X (offset e d)
  have hx (i : I) := ((gauge_half M b).2 i).taylor (by decide)
  have hf := (gauge_half M b).1.taylor (by decide)
  have hb := (offset_drift_half M i j).taylor (by decide)
  simp only [shiftDrift_eq,TorusLapse.output_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ((((hf.mul (TaylorJet.const _)).add (taylor_lie (A:=X) (B:=fun _ => delta)
    hx (fun _ _ => TaylorJet.const _) i j)).add (hb.scale (-4/c))).add
    (hf.mul ((offset_X_taylor M i j).add (hb.scale (-2/c))))).add
    (taylor_lie (A:=X) (B:=H) hx (offset_X_taylor M) i j)

#print axioms gauge_half
#print axioms offset_N_taylor
#print axioms offset_speed
end ADM.Quantum.Osgood
