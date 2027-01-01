import TorusClipCharge
import TorusMetricSmooth
import TorusSmoothRecompute

/-! # Translation symmetry kills the first derivative in every omitted wave direction -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

/-- Both free oscillatory components vanish. No restrictions on the ten shear
coordinates are imposed here. -/
def Pure (d : State) : Prop := d.2.1.2 = 0 ∧ d.2.2.2 = 0

theorem Pure.truncate (h : Pure d) (S : Finset Site) : cutoff S d = d := by
  rw [cutoff_apply,h.1,h.2,map_zero]
  exact Prod.ext rfl (Prod.ext (Prod.ext rfl h.1.symm) (Prod.ext rfl h.2.symm))

theorem Pure.vacuum (h : Pure d) (hd : Ball s u.t d) :
    LatticeExact.Vacuum c (u.z d) (u.W d) := by
  rcases d with ⟨r,⟨a,y⟩,b,z⟩
  change y = 0 ∧ z = 0 at h
  rcases h with ⟨rfl,rfl⟩
  exact u.diagonal hd

private theorem half_turn (i : Site) :
    ∃ v : Point, ∀ x : LatticeChart.Coord {i}, LatticeChart.orbit v x = -x := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (TensorForm.forward_ne i.1.property)
  have hm : (i.1.val k : ℝ) ≠ 0 := by exact_mod_cast hk
  let v := (0 : Point) + (Real.pi / (i.1.val k : ℝ)) • axis k
  have hv : LocalHessian.phase i.1.val v = Real.pi := by
    unfold v
    rw [LocalHessian.phase_axis]
    simp [LocalHessian.phase,mul_div_cancel₀ _ hm]
  refine ⟨v,fun x => ?_⟩
  funext j b
  have he : j.val = i := Finset.mem_singleton.mp j.property
  have hph : LocalHessian.phase j.val.1.val v = Real.pi := by rw [he,hv]
  rw [LatticeChart.orbit]
  fin_cases b
  · change LatticeCharge.rotate v (LatticeChart.extend x) (idx j.val 0) = -x j 0
    rw [LatticeCharge.rotate_sine,hph,Real.cos_pi,Real.sin_pi,
      LatticeChart.extend_at _ j.val j.property]
    simp
  · change LatticeCharge.rotate v (LatticeChart.extend x) (idx j.val 1) = -x j 1
    rw [LatticeCharge.rotate_cosine,hph,Real.cos_pi,Real.sin_pi,
      LatticeChart.extend_at _ j.val j.property 1]
    simp

private theorem line_turn (i : Site) (hd : Pure d) (W : State)
    (h₀ : W.1 = 0) (hx : W.2.1.1 = 0) (hp : W.2.2.1 = 0) :
    ∃ v : Point, ∀ t : ℝ, project {i} (d + t • (-W)) =
      TorusQuantum.action v (project {i} (d + t • W)) := by
  obtain ⟨v,hv⟩ := half_turn i
  refine ⟨v,fun t => ?_⟩
  have hpr (w : State) : project {i} w =
      (w.1,(w.2.1.1,finiteModes {i} w.2.1.2),(w.2.2.1,finiteModes {i} w.2.2.2)) := rfl
  simp only [hpr,TorusQuantum.action,TorusQuantum.orbit,hv,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Prod.fst_neg,Prod.snd_neg,h₀,hx,hp,hd.1,hd.2,
    neg_zero,smul_zero,add_zero,zero_add,smul_neg,map_neg]

#print axioms Pure.vacuum
#print axioms line_turn

private theorem cut_deriv (u : Atlas s c) (hd : Ball s u.t d) (hp : Pure d)
    (i : Site) (W : State) (hW : cutoff {i} W = W)
    (h₀ : W.1 = 0) (hx : W.2.1.1 = 0) (hm : W.2.2.1 = 0) :
    fderiv ℝ u.H d W = 0 := by
  have hl (A : State) : HasDerivAt (fun t : ℝ => d + t • A) A 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add d
  have hl' (A : State) : ∀ᶠ t : ℝ in 𝓝 0, Ball s u.t (d + t • A) :=
    (hl A).continuousAt.eventually (by simpa using hd.nhds)
  have hf (A : State) : HasDerivAt (fun t : ℝ => u.H (d + t • A))
      (fderiv ℝ u.H d A) 0 := by
    have hD : HasFDerivAt u.H (fderiv ℝ u.H d) (d + (0:ℝ) • A) := by
      simpa using (u.analytic_H hd).differentiableAt.hasFDerivAt
    have e := hD.comp_hasDerivAt 0 (hl A)
    exact e
  obtain ⟨v,hv⟩ := line_turn i hp W h₀ hx hm
  have he : (fun t : ℝ => u.H (d + t • (-W))) =ᶠ[𝓝 0] fun t => u.H (d + t • W) := by
    filter_upwards [hl' W,hl' (-W)] with t ht hn
    have e := Clip.translation_proj v ht hn (hv t)
    simpa only [map_add,map_smul,map_neg,hp.truncate,hW] using e
  have e := (hf (-W)).unique ((hf W).congr_of_eventuallyEq he)
  rw [map_neg] at e
  linarith

theorem wave_zero (u : Atlas s c) (hd : Ball s u.t d) (hp : Pure d) (i : Index) :
    u.velocity d (modeUnit i) = 0 ∧ u.force d (modeUnit i) = 0 := by
  let j := site i
  have hw : liftCoord {j} (projectCoord {j} (modeUnit i)) = modeUnit i :=
    lift_project_wave (Finset.mem_singleton_self j) i.2.2
  have hp' : cutoff {j} (0,0,modeUnit i) = (0,0,modeUnit i) := by
    change ((0:ℝ),liftCoord {j} (projectCoord {j} 0),liftCoord {j} (projectCoord {j} (modeUnit i))) = _
    rw [hw,map_zero,map_zero]
  have hx' : cutoff {j} (0,modeUnit i,0) = (0,modeUnit i,0) := by
    change ((0:ℝ),liftCoord {j} (projectCoord {j} (modeUnit i)),liftCoord {j} (projectCoord {j} 0)) = _
    rw [hw,map_zero,map_zero]
  rw [Atlas.velocity,Atlas.force,cut_deriv u hd hp j _ hp' rfl rfl rfl,
    cut_deriv u hd hp j _ hx' rfl rfl rfl,mul_zero,mul_zero]
  exact ⟨rfl,rfl⟩

#print axioms wave_zero

end ADM.Quantum.TorusAtlas.Homogeneous
