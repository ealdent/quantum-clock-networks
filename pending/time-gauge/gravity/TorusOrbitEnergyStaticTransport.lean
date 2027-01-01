import TorusOrbitEnergyStaticDar

/-! # The logarithmic propagation bound with no unproved nonlinear inputs -/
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
open TorusAtlas (weaken_apply weakCoord_apply)
open LatticeAtlas (lighter lighter_apply)
variable {L : ℝ}
variable {E W : ℝ}

theorem static_transport (M : Margin u a e) (S : StaticScaling u a e)
    (h : StaticBounds u a e L) (hD : 1 ≤ D) (R : StaticRemainder u a e D B)
    (hB : 0 ≤ B) (hj : ClipBound a J) (hd : d ∈ domain s a) (hr : |d.1-s| ≤ a/2)
    (hu : Estatic u e d ≤ D / exp 1) (x p : Slots) :
    |flowError u a (staticEnergy u e) d x p| ≤
      (staticTimePrice a L + staticRate c L B J * siteTotal) * phi D (Estatic u e d) := by
  rw [flowError,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (static_time_bound M S h hd hr hD hu)
    (static_sum M h R hB hj hd hu x p))

theorem static_nine (M : Margin u a e) (S : StaticScaling u a e)
    (h : StaticBounds u a e L) (ht : T ≤ a/2) :
    ∃ D > 0, ∃ C ≥ 0, BoundNine T D C M.window (staticEnergy u e) := by
  obtain ⟨D,hD,hE⟩ := static_range M
  obtain ⟨B,hB,R⟩ := static_log_remainder M S h hD
  obtain ⟨J,_,hj⟩ := clip_derivative_cap M.window.pos
  refine ⟨D,zero_lt_one.trans_le hD,_,add_nonneg (staticTimePrice_pos M.pos L).le
    (mul_nonneg (staticRate_nn h.pos.le hB c J) siteTotal_nn),fun t ht' x p => ?_⟩
  have hr : |s+t-s| ≤ a/2 := by simpa only [add_sub_cancel_left] using ht'.trans ht
  have hd : world s t M.window.pos x p ∈ domain s a := TorusAtlas.Clip.domain_bound M.window.pos
    (show |s+t-s| ≤ a from by linarith [M.pos]) _ _
  exact static_transport M S h hD R hB hj hd hr (hE _ hd) x p

theorem static_vacuum (M : Margin u a e) (hr : |r-s| ≤ a) :
    LatticeExact.Vacuum c (u.z (staticState r e)) (u.W (staticState r e)) :=
  u.diagonal (x:=0) (a:=e) (b:=0) (M.center_inside hr)

#print axioms static_transport
#print axioms static_nine
#print axioms static_vacuum
end ADM.Quantum.Osgood
