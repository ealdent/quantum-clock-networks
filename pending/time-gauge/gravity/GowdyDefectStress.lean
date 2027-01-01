import GowdyDefectWeak

/-! # The escaping wave has minimal energy and carries the lost flux -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


variable {f g : Field} (A : ℝ) {z : Point}

theorem first (hf : Smooth2 f) : Smooth1 f :=
  fun p hp => (hf.at_point p hp).of_le (by norm_num)

theorem Weak.mul {F : ℕ → Field} (h : Weak F f) (hg : Smooth1 g) :
    Weak (fun n => g * F n) (g*f) := by
  refine ⟨fun n => hg.cont.mul (h.src n),hg.cont.mul h.dst,?_⟩
  intro w hw a b t ht
  have h' := h.tested (w:=w*g) (fun p hp => (hw p hp).mul (hg p hp)) a b ht
  simpa only [test,mul_assoc] using h'

theorem Weak.add {F G : ℕ → Field} (h : Weak F f) (H : Weak G g) :
    Weak (fun n => F n + G n) (f+g) := by
  simpa using h.sub ((Weak.fixed (g:=0) continuousOn_const).sub H)

def outgoing (f : Field) := dt f + dx f

theorem outgoing_zero (hz : 0 < z.1) :
    Tendsto (fun y : Sample => outgoing (high A y.1).q y.2) (near z) (𝓝 0) := by
  have h := (null_zero A hz).div (at_time z) hz.ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [positive hz] with y hy
  rw [outgoing,Pi.add_apply,Pair.dt_q _ hy,Pair.dx_q,Pi.div_apply]
  field_simp

theorem outgoing_uniform :
    TendstoLocallyUniformlyOn (fun n => outgoing (high A n).q) 0 atTop halfPlane :=
  local_of_joint (fun _ _ => continuousAt_const) (fun _ => outgoing_zero A)

theorem weak_high_flux :
    Weak (fun n => flux (high A n).q) (fun _ => -J A) := by
  let b : Field := fun p => J A*(p.1-p.2)
  have hb : Smooth1 b := fun _ _ => contDiffAt_const.mul (contDiffAt_fst.sub contDiffAt_snd)
  refine (Weak.derivative (f:=fun n => (high A n).G) (fun n => first (high A n).smooth_G)
    hb (fun _ => level_residual A)).congr (fun n p hp => ((high A n).solves p hp).2.2) ?_
  intro p _
  have h := ((hasDerivAt_id' p.2).const_sub p.1).const_mul (J A)
  rw [mul_neg,mul_one] at h
  exact h.deriv

theorem weak_flux :
    Weak (fun n => flux (phi A n)) (fun p => flux (low A).q p - J A) := by
  refine (Weak.derivative (f:=gamma A) (fun n => first (smooth_gamma A n))
    (first (effective_smooth A)) (fun _ => gamma_limit A)).congr
    (fun n p hp => (reduced A n p hp).2.2) ?_
  intro p hp
  rw [effective_x A p hp,((low A).solves p hp).2.2]

theorem weak_high_energy :
    Weak (fun n => energy (high A n).q) (fun _ => J A) := by
  have h : Weak (fun n => energy (high A n).q + flux (high A n).q) 0 := by
    refine .strong (fun n => (high A n).smooth_q.energy_smooth.cont.add
      (high A n).smooth_q.flux_smooth.cont) continuousOn_const ?_
    intro p hp
    have hh := ((at_time p).div_const 2).mul ((outgoing_zero A hp).pow 2)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
    exact hh.congr fun y => (null_square (high A y.1).q y.2).symm
  refine (h.sub (weak_high_flux A)).congr (fun n p _ => add_sub_cancel_right _ _) ?_
  intro p _
  simp

theorem weak_energy :
    Weak (fun n => energy (phi A n)) (fun p => energy (low A).q p + J A) := by
  have h : Weak (fun n => energy (phi A n) + flux (phi A n))
      (energy (low A).q + flux (low A).q) := by
    have hc := (low A).smooth_q
    refine .strong (fun n => (smooth_phi A n).energy_smooth.cont.add
      (smooth_phi A n).flux_smooth.cont) (hc.energy_smooth.cont.add hc.flux_smooth.cont) ?_
    intro p hp
    have hq := (at_half (hc.first_t.cont.add hc.first_x.cont) p hp).tendsto.comp (at_point p)
    have hh := ((at_time p).div_const 2).mul ((hq.add (outgoing_zero A hp)).pow 2)
    rw [add_zero] at hh
    rw [Pi.add_apply,null_square]
    refine hh.congr' ?_
    filter_upwards [positive hp] with y hy
    rw [Pi.add_apply,null_square,phi,Pair.dt_sum _ _ _ hy,Pair.dx_sum _ _ _ hy]
    simp only [Function.comp_apply,Pi.add_apply,outgoing]
    ring
  refine (h.sub (weak_flux A)).congr (fun n p _ => add_sub_cancel_right _ _) ?_
  intro p _
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

theorem escaping_energy {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    TendstoUniformlyOn (fun n r => total (energy (high A n).q) r 0)
      (fun _ => 2*Real.pi * J A) atTop (uIcc s t) := by
  have h := (weak_high_energy A).uniform (w:=1) (fun _ _ => contDiffAt_const)
    0 (2*Real.pi) hs ht
  unfold test integrated at h
  simpa [total,intervalIntegral.integral_const] using h

#print axioms weak_high_flux
#print axioms weak_high_energy
#print axioms weak_energy
#print axioms weak_flux
#print axioms escaping_energy

end ADM.Gowdy.Defect
