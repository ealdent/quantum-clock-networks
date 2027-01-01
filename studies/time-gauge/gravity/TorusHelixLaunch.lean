import TorusHelixKick

/-! # Small initial data launch a genuinely moving helical mode -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

theorem launch (u : Atlas s c) {δ : ℝ} (hδ : 0 < δ) {U : Set Params}
    (hU : U ∈ 𝓝 (origin s)) :
    ∃ p : ℝ, p ≠ 0 ∧ |p| < δ ∧ kick s p ∈ U ∧ 0 < velocity u (kick s p) := by
  have ht : Tendsto (fun r : ℝ => -c*r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (((continuous_const (y := -c)).mul continuous_id').tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have hk : Tendsto (fun r : ℝ => kick s (-c*r)) (𝓝[>] 0) (𝓝 (origin s)) := by
    simpa only [mul_zero,kick_origin] using
      ((kick_continuous s c).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h₀ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have h₁ := ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < δ by simpa using hδ))
  obtain ⟨r,hr,ha,hu,hp,a,hm,he⟩ := (h₀.and (h₁.and ((hk.eventually hU).and
    ((hk.eventually (prepared_near u)).and (hk.eventually (small_root u)))))).exists
  refine ⟨-c*r,mul_ne_zero (neg_ne_zero.mpr u.branch) hr.ne',ha,hu,?_⟩
  obtain ⟨b⟩ := gauge_exists u
  rw [kick_velocity b hp hm he]
  have hn := b.oriented (lift (kick s (-c*r))) 0
  have hn' : 0 < -(c * eval 0 (b.N (lift (kick s (-c*r))))) := neg_pos.mpr hn
  convert mul_pos (mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) hn')
    (Real.exp_pos (-(3*s)))) hr using 1
  ring

theorem shifted_ne {p : ℝ} (hp : p ≠ 0) (hd : Ball s u.t (lift (kick s p))) :
    u.Z (lift (kick s p)) ≠ 0 := by
  intro hz
  have hs := u.scalar hd
  rw [Atlas.P,hz,add_zero] at hs
  have he := traceEquation_eval hd 0 0
  rw [lift_apply] at hs he
  rw [zero_smul,add_zero,hs,map_zero] at he
  simp [traceEquation,kick,equation,traceTerm,kinetic,hp,u.branch] at he

#print axioms launch
#print axioms shifted_ne

end ADM.Quantum.TorusAtlas.Helix
