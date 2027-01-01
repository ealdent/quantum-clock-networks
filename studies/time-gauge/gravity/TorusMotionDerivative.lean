import TorusMotionSecant

/-! # Differentiation at fixed waves without differentiating a Poisson inverse -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}
open TorusAtlas.Local (JointAt)
open TorusAtlas (weaken)
open TorusLapse (Cap)
variable {ε : ℝ} {F : Input → R}

variable {K : ℝ} {v : Input}

theorem low_same (hv : low v = v) (d : Input) (t : ℝ) :
    waveQ (d+t • v) = waveQ d ∧ freeP (d+t • v) = freeP d := by
  have hq : v.2.1.2 = 0 := congrArg (fun x : Input => x.2.1.2) hv.symm
  have hp : v.2.2.2 = 0 := congrArg (fun x : Input => x.2.2.2) hv.symm
  simp only [waveQ,freeP,high,Prod.snd_add,Prod.fst_add,
    show (t • v).2.1.2 = t • v.2.1.2 from rfl,show (t • v).2.2.2 = t • v.2.2.2 from rfl,
    hq,hp,smul_zero,add_zero,and_self]

private theorem differentiate_bound (hk : 0 < K) (hd : Ball s u.t d)
    (hv : low v = v) (hn : ‖v‖ ≤ 1)
    (he : ∀ᶠ e in 𝓝 d, waveQ e = waveQ d → freeP e = freeP d →
      |excess u e - excess u d| ≤ K * ‖e - d‖ * waveSize d *
        (sqrt (excess u d) + ‖e - d‖ * waveSize d)) :
    |fderiv ℝ (excess u) d v| ≤ K * sqrt (excess u d) * waveSize d := by
  have h : DifferentiableAt ℝ (excess u) d :=
    (u.analytic_H hd).differentiableAt.sub
      ((u.analytic_H (low_ball hd)).differentiableAt.comp d lowMap.differentiableAt)
  have hD : HasDerivAt (fun t : ℝ => excess u (d+t • v)) (fderiv ℝ (excess u) d v) 0 :=
    h.hasFDerivAt.hasLineDerivAt v
  have ht : Tendsto (fun t : ℝ => d+t • v) (𝓝[>] 0) (𝓝 d) := by
    simpa using ((show Continuous (fun t : ℝ => d+t • v) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

  have hl : Tendsto (fun t : ℝ =>
      K * (sqrt (excess u d) + t * waveSize d) * waveSize d)
      (𝓝[>] 0) (𝓝 (K * sqrt (excess u d) * waveSize d)) := by
    have hh : Continuous (fun t : ℝ =>
      K * (sqrt (excess u d) + t * waveSize d) * waveSize d) := by fun_prop
    simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  refine le_of_tendsto_of_tendsto hD.tendsto_slope_zero_right.abs hl ?_
  filter_upwards [ht.eventually he,self_mem_nhdsWithin] with t h₁ h₂
  have hp : 0 < t := h₂
  obtain ⟨hq,hm⟩ := low_same hv d t
  have h₃ := h₁ hq hm
  have hr : ‖d+t • v - d‖ ≤ t := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn hp.le
  have hm₀ := size_nn d
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hp]
  rw [inv_mul_le_iff₀ hp]
  exact h₃.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hk.le) hm₀)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr hm₀))
    (by positivity) (by positivity)).trans_eq (by ring))


theorem derivative (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d in 𝓝 (center s), ∀ v : Input, low v = v → ‖v‖ ≤ 1 →
      |fderiv ℝ (excess u) d v| ≤ K * sqrt (excess u d) * waveSize d := by
  obtain ⟨K,hk,h⟩ := secant u
  rw [nhds_prod_eq] at h
  obtain ⟨V,hV,T,hT,hsub⟩ := mem_prod_iff.mp h
  refine ⟨K,hk,?_⟩
  filter_upwards [u.near,interior_mem_nhds.mpr hV,hT] with d hd hi ht v hv hn
  apply differentiate_bound hk hd hv hn
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with e he
  exact hsub (show (e,d) ∈ V ×ˢ T from ⟨he,ht⟩)

#print axioms derivative
#print axioms low_same

end ADM.Quantum.Motion
