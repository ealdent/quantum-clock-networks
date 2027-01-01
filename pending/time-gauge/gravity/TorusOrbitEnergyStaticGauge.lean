import TorusOrbitEnergyStaticLinear

/-! # Uniform coercivity for the actual lapse and shift -/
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

open TorusInterpolation (dot_entry vector_poincare)
open LatticeGauge (square normSq)
open TorusLapse (output estimated energy density JX)

/-- The variable coefficients remain inside the coercive patch. -/
theorem offset_estimate (hd : Ball s u.t d) (f : R) (X : Vec R) (Y : Tensor R)
    (hm : ∀ j, avg (X j) = 0)
    (ht : LatticeAtlas.Free (output (u.X d) Y (u.X d + (-2/c:ℝ) • shiftDrift u d) f X))
    (j : I) : avg (f*f) ≤ avg ((3:ℝ) • pair Y Y) ∧
      avg (X j*X j) ≤ avg ((3:ℝ) • pair Y Y) := by
  have h := estimated (u.freeX d) (by norm_num : (0:ℝ) ≤ 1/1000) (by norm_num)
    (u.cap d) (u.cap_normal hd) ht
  have hX := (dot_entry X j).trans (vector_poincare X hm)
  rw [energy,density,map_add] at h
  rw [← sq f,map_smul,smul_eq_mul]
  constructor <;> linarith only [h,hX,square f,normSq (JX X)]

theorem offset_gauge (M : Margin u a e) (b : Gauge u) :
    Fine s a 29 (fun d => traceGauge b (offset e d)) ∧
    ∀ j, Fine s a 29 (fun d => b.shift (offset e d) j) := by
  let Y := fun d => (-4/c:ℝ) • shiftDrift u (offset e d)
  have hy (i j : I) : Fine s a 30 (fun d => Y d i j) := (offset_drift M i j).scale _
  have h := ((fine_pair (A:=Y) (B:=Y) hy hy).scale 3).mean
  have hc (d : ChartState) (hd : d ∈ domain s a) (j : I) :=
    offset_estimate (M.inside hd) (traceGauge b (offset e d)) (b.shift (offset e d)) (Y d)
      (b.zero _) (by unfold Y; rw [← shiftDrift_eq]; exact b.isFree (M.inside hd)) j
  constructor
  · apply ((traceGauge_uniform M.wide b).offset M).fine0.interpolate (n:=30) _
      (by decide) (by decide)
    exact h.congr (fun d hd => (hc d hd 0).1)
  intro j
  apply ((shift_uniform M.wide b j).offset M).fine0.interpolate (n:=30) _
    (by decide) (by decide)
  exact h.congr (fun d hd => (hc d hd j).2)

#print axioms offset_estimate
#print axioms offset_gauge
end ADM.Quantum.Osgood
