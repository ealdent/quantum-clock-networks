import TorusOrbitEnergyStaticHalf

/-! # First metric differences about the constant background -/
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

open TorusModuli (uniform)
variable (M : Margin u a e)
include M

theorem offset_X_taylor (i j : I) :
    TaylorJet s a (fun d => u.X (offset e d) i j) := by
  apply ((TaylorJet.const (TorusModuli.uniform e i j)).add
    ((X_taylor M.window i j).scale 2)).congr
  intro d hd
  rw [M.X_offset hd]
  rfl

theorem offset_q_taylor (i j : I) :
    TaylorJet s a (fun d => (Quantum.g (u.core (offset e d))).q i j) := by
  apply ((TaylorJet.const (delta i j)).add (offset_X_taylor M i j)).congr
  intro d _
  rw [u.metric]
  rfl


theorem offset_det :
    TaylorJet s a (fun d => det (Quantum.g (u.core (offset e d))).q) := by
  have hq := offset_q_taylor M
  unfold det
  exact ((hq 0 0 |>.mul (((hq 1 1).mul (hq 2 2)).sub ((hq 1 2).mul (hq 2 1)))).sub
    ((hq 0 1).mul (((hq 1 0).mul (hq 2 2)).sub ((hq 1 2).mul (hq 2 0))))).add
    ((hq 0 2).mul (((hq 1 0).mul (hq 2 1)).sub ((hq 1 1).mul (hq 2 0))))

omit M in
theorem TaylorJet.at_center (h : JetBound s a 0 f) :
    TaylorJet s a (fun d => f (ttRay 0 d)) := by
  refine ⟨h.ray (t:=0) (by norm_num),JetBound.zero.congr ?_,JetBound.zero.congr ?_⟩
  · intro d _
    simp [deviation,ttRay_mul]
  intro d _
  simp [secondDiff,ttRay_mul]

omit M in
theorem volume_distance (z y : Q) (x : Point) :
    eval x (((Quantum.g z).v - (Quantum.g y).v) * ((Quantum.g z).v - (Quantum.g y).v)) ≤
      eval x (((Quantum.g y).w * (det (Quantum.g z).q - det (Quantum.g y).q)) *
        ((Quantum.g y).w * (det (Quantum.g z).q - det (Quantum.g y).q))) := by
  have hz : 0 < eval x (Quantum.g z).v := Torus.volume_positive _ (admissible z).2.2.2 x
  have hy : 0 < eval x (Quantum.g y).v := Torus.volume_positive _ (admissible y).2.2.2 x
  have he := congrArg (eval x) (Quantum.g y).volume
  rw [← g_square,← g_square]
  simp only [map_mul,map_sub,map_one] at he ⊢
  have hw : 0 < eval x (Quantum.g y).w := pos_of_mul_pos_right (by rw [he]; norm_num) hy.le
  have h : 1 ≤ (eval x (Quantum.g y).w * (eval x (Quantum.g z).v + eval x (Quantum.g y).v))^2 := by
    rw [mul_add,mul_comm _ (eval x (Quantum.g y).v),he]
    nlinarith [mul_pos hw hz]
  have ho := mul_le_mul_of_nonneg_left h
    (sq_nonneg (eval x (Quantum.g z).v - eval x (Quantum.g y).v))
  linarith only [ho]

theorem offset_volume_small :
    JetBound s a 6 (deviation (fun d => (Quantum.g (u.core (offset e d))).v)) := by
  have hv := (core_v_uniform M.wide).offset M
  have hw := ((core_w_uniform M.wide).offset M).ray (t:=0) (by norm_num)
  have hh := hw.mul (offset_det M).variation
  apply (hv.sub (hv.ray (t:=0) (by norm_num))).interpolate (n:=7) _ (by decide) (by decide)
  exact (hh.mul hh).mean.congr (fun _ _ => TorusSpace.KernelTrace.mean_mono (volume_distance _ _))

#print axioms offset_det
#print axioms offset_volume_small
end ADM.Quantum.Osgood
