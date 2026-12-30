import TorusOrbitEnergyStaticRicci

/-! # Momentum and drift are first order in the physical perturbation -/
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
open TorusMetric (normal bend drift)
variable (M : Margin u a e)
include M

theorem offset_Z (i j : I) : Fine s a 30 (fun d => u.Z (offset e d) i j) := by
  let V := fun d => vectorEq (u.core (offset e d)) (bareTensor u (offset e d))
  have hl := (offset_scalar M).mul (offset_scalar M)
  have hv := fine_dot (A:=V) (B:=V) (offset_vector M) (offset_vector M)
  have h := (hl.add hv).scale 100
  apply ((Z_uniform M.wide i j).offset M).fine0.interpolate (n:=31) _ (by decide) (by decide)
  apply h.mean.congr
  intro d hd
  rw [map_smul,map_add,smul_eq_mul]
  exact TorusInterpolation.chart_component (M.inside hd) i j

theorem offset_P (i j : I) : Fine s a 30 (fun d => u.P (offset e d) i j) :=
  ((offset_bare M i j).mono (show 30 ≤ 31 by decide)).add (offset_Z M i j)

def shiftDrift (u : Atlas s c) (d : ChartState) := drift d.1 (u.core d) (u.P d)

omit M in
theorem shiftDrift_eq (b : Gauge u) (d : ChartState) :
    b.speed d = TorusLapse.output (u.X d) ((-4/c : ℝ) • shiftDrift u d)
      (u.X d + (-2/c:ℝ) • shiftDrift u d) (traceGauge b d) (b.shift d) := by
  rw [TorusLapse.output_eq]
  exact TorusLapse.physical_eq u.branch _ _ _ _

theorem offset_drift (i j : I) :
    Fine s a 30 (fun d => shiftDrift u (offset e d) i j) := by
  let P := fun d => u.P (offset e d)
  let Q := fun d => (Quantum.g (u.core (offset e d))).q
  have hq (i j : I) : Fine s a 0 (fun d => Q d i j) :=
    ((core_q_uniform M.wide i j).offset M).fine0
  have h₁ := fine_both (A:=Q) (B:=P) hq (offset_P M) i j
  have h₂ := fine_pair (A:=Q) (B:=P) hq (offset_P M)
  have h₃ := ((core_w_uniform M.wide).offset M).fine0.mul
    ((h₁.scale 2).sub (h₂.mul (hq i j)))
  simpa only [shiftDrift,drift,bend,normal,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,neg_one_mul,
    offset,Q,P] using h₃.exp (-1)

#print axioms offset_Z
#print axioms offset_P
#print axioms offset_drift
end ADM.Quantum.Osgood
