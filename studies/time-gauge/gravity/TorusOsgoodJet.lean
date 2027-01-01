import TorusOsgoodSmooth

/-! # Low variable derivatives with explicit powers of the quantization unit -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 600000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {a b d : ℝ} {K : Set E}


structure JetCap (K : Set E) (f : E → F) (a d : ℝ) : Prop where
  nonneg : 0 ≤ a
  scale : 0 ≤ d
  smooth : ∀ x ∈ K, ContDiffAt ℝ 2 f x
  first : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ a*d
  second : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ a*d^2

theorem JetCap.diff (h : JetCap K f a d) {x : E} (hx : x ∈ K) : DifferentiableAt ℝ f x :=
  (h.smooth x hx).differentiableAt (by norm_num)

theorem JetCap.diff₂ (h : JetCap K f a d) {x : E} (hx : x ∈ K) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  ((h.smooth x hx).fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl

theorem JetCap.contDiff (h : JetCap univ f a d) : ContDiff ℝ 2 f :=
  contDiff_iff_contDiffAt.mpr fun x => h.smooth x (mem_univ _)

theorem JetCap.compact (hk : IsCompact K) (h : ∀ x ∈ K, ContDiffAt ℝ 2 f x) :
    ∃ a, JetCap K f a 1 := by
  have hf (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    (h x hx).fderiv_right (by norm_num)
  obtain ⟨l,hl⟩ := hk.exists_bound_of_continuousOn (f:=fderiv ℝ f)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn (f:=fderiv ℝ (fderiv ℝ f))
    (fun x hx => ((hf x hx).fderiv_right (m:=0) (by norm_num)).continuousAt.continuousWithinAt)
  exact ⟨max (max l r) 0, le_max_right _ _,zero_le_one,h,
    fun x hx => by simpa only [mul_one] using (hl x hx).trans ((le_max_left l r).trans (le_max_left _ 0)),
    fun x hx => by simpa only [one_pow,mul_one] using (hr x hx).trans ((le_max_right l r).trans (le_max_left _ 0))⟩

theorem JetCap.shift (h : JetCap univ f a d) (z : F) :
    JetCap univ (fun x => z + f x) a d := by
  have e : fderiv ℝ (fun x => z + f x) = fderiv ℝ f := funext fun _ => fderiv_const_add z
  exact ⟨h.nonneg,h.scale,fun x hx => contDiffAt_const.add (h.smooth x hx),
    by rw [e]; exact h.first,by rw [e]; exact h.second⟩

theorem JetCap.clm (A : E →L[ℝ] F) : JetCap univ A ‖A‖ 1 := by
  have he : fderiv ℝ A = Function.const E A := funext fun _ => A.fderiv
  refine ⟨norm_nonneg _,zero_le_one,fun _ _ => A.contDiff.contDiffAt,
    fun x _ => by rw [A.fderiv,mul_one],fun x _ => ?_⟩
  rw [he,fderiv_const]
  change ‖(0 : E →L[ℝ] E →L[ℝ] F)‖ ≤ _
  exact (norm_zero (E := E →L[ℝ] E →L[ℝ] F)).le.trans (by positivity)

theorem JetCap.dilate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (hd : 0 ≤ d) :
    JetCap univ (fun x : E => d • x) 1 d := by
  let A := d • ContinuousLinearMap.id ℝ E
  have he : fderiv ℝ A = Function.const E A := funext fun _ => A.fderiv
  change JetCap univ A 1 d
  refine ⟨zero_le_one,hd,fun _ _ => A.contDiff.contDiffAt,fun x _ => ?_,fun x _ => ?_⟩
  · rw [A.fderiv,one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ hd fun x => by
      change ‖d • x‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg hd]
  · rw [he,fderiv_const]
    change ‖(0 : E →L[ℝ] E →L[ℝ] E)‖ ≤ _
    exact (norm_zero (E := E →L[ℝ] E →L[ℝ] E)).le.trans (by positivity)

#print axioms JetCap.compact
#print axioms JetCap.dilate
end ADM.Quantum.Osgood
