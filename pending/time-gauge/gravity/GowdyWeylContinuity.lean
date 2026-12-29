import GowdyWeylStrong

/-! # Joint strong continuity for all canonical matrices

The overlap of two Gaussians is continuous in each width and shear
because the real part of its Gaussian exponent stays strictly negative.
No assumptions about boundedness of matrix entries at infinity are needed.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open UV

private def coeff (u s v t : ℝ) : ℂ :=
  (((u+v)/2:ℝ):ℂ) + (((s-t)/2:ℝ):ℂ)*Complex.I

private theorem mixed (u s v t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    ⟪gaussian u s hu,gaussian v t hv⟫_ℂ =
    (prefactor u:ℂ) * prefactor v * ((Real.pi:ℂ) / coeff u s v t)^(1/2:ℂ) := by
  have hp : 0 < (coeff u s v t).re := by
    simp [coeff]
    positivity
  rw [L2.inner_def,← integral_gaussian_complex hp,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [gaussian_ae u s hu,gaussian_ae v t hv] with x hx hy
  simp only [hx,hy,RCLike.inner_apply',shape,map_mul,← Complex.exp_conj,
    map_add,Complex.conj_ofReal,Complex.conj_I]
  rw [mul_mul_mul_comm,← Complex.exp_add,coeff]
  congr 2
  push_cast
  ring

variable {ι : Type*} {l : Filter ι}

theorem gaussian_tendsto {v t : ι → ℝ} {u s : ℝ}
    (hv : ∀ i, 0 < v i) (hu : 0 < u)
    (h₁ : Tendsto v l (𝓝 u)) (h₂ : Tendsto t l (𝓝 s)) :
    Tendsto (fun i => gaussian (v i) (t i) (hv i)) l (𝓝 (gaussian u s hu)) := by
  apply tendsto_from_inner (by intro i; rw [gaussian_norm,gaussian_norm])
  simp only [mixed]
  have hn : Tendsto (fun i => prefactor (v i)) l (𝓝 (prefactor u)) := by
    have hp : 0 < Real.sqrt (Real.sqrt (Real.pi/u)) := by positivity
    exact ((tendsto_const_nhds.div h₁ hu.ne').sqrt.sqrt).inv₀ hp.ne'
  have hb : Continuous (fun z : ℝ × ℝ => coeff u s z.1 z.2) := by unfold coeff; fun_prop
  have he : coeff u s u s = (u:ℂ) := by simp [coeff]
  have hz : coeff u s u s ≠ 0 := he ▸ Complex.ofReal_ne_zero.mpr hu.ne'
  have hd : (Real.pi:ℂ) / coeff u s u s ∈ Complex.slitPlane := by
    rw [he,← Complex.ofReal_div,Complex.ofReal_mem_slitPlane]
    positivity
  have ht : Tendsto (fun i => coeff u s (v i) (t i)) l (𝓝 (coeff u s u s)) :=
    (hb.tendsto (u,s)).comp (h₁.prodMk_nhds h₂)
  exact (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hn)).mul
    ((tendsto_const_nhds.div ht hz).cpow tendsto_const_nhds hd)

section
variable {m : ι → Step} {M : Step} (hm : ∀ i, (m i).det = 1) (h : M.det = 1)
  (ha : Tendsto (fun i => (m i).a) l (𝓝 M.a))
  (hb : Tendsto (fun i => (m i).b) l (𝓝 M.b))
  (hc : Tendsto (fun i => (m i).c) l (𝓝 M.c))
  (hd : Tendsto (fun i => (m i).d) l (𝓝 M.d))
include ha hb hc hd

theorem chosen_tendsto :
    Tendsto (fun i => chosen (m i) (hm i)) l (𝓝 (chosen M h)) := by
  have hr := (ha.pow 2).add (hb.pow 2)
  have hp := (row_pos M h).ne'
  have hs : Tendsto (fun i => squeezed (m i) (hm i)) l (𝓝 (squeezed M h)) :=
    gaussian_tendsto (fun i => width_pos (m i) (hm i)) (width_pos M h)
      (tendsto_const_nhds.div hr hp) (((ha.mul hc).add (hb.mul hd)).div hr hp)
  have ho : Tendsto (fun i => ⟪vacuum,squeezed (m i) (hm i)⟫_ℂ) l
      (𝓝 ⟪vacuum,squeezed M h⟫_ℂ) := tendsto_const_nhds.inner hs
  have hz : (‖⟪vacuum,squeezed M h⟫_ℂ‖:ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    intro he
    have hh := squeezed_overlap M h
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hh
    exact (one_div_pos.mpr (alpha_pos M h)).ne hh
  exact (ho.star.div ((Complex.continuous_ofReal.tendsto _).comp ho.norm) hz).smul hs

theorem U_tendsto (f : H) :
    Tendsto (fun i => U (m i) (hm i) f) l (𝓝 (U M h f)) := by
  refine vacuum_total.tendsto (fun i => U (m i) (hm i)) (U M h) ?_ f
  rintro ⟨q,p⟩
  dsimp only [orbit]
  simp only [U_orbit]
  refine joint (V := fun i => W ((m i).top q p) ((m i).bot q p))
    (A := W (M.top q p) (M.bot q p)) ?_ (chosen_tendsto hm h ha hb hc hd)
  exact W_tendsto ((ha.mul_const q).add (hb.mul_const p))
    ((hc.mul_const q).add (hd.mul_const p)) _

theorem U_joint {f : ι → H} {g : H} (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => U (m i) (hm i) (f i)) l (𝓝 (U M h g)) :=
  joint (V := fun i => U (m i) (hm i)) (A := U M h) (U_tendsto hm h ha hb hc hd g) hf

end

def ident : Step := ⟨1,0,0,1⟩

theorem ident_det : ident.det = 1 := by simp [ident,Step.det]

theorem U_ident (f : H) : U ident ident_det f = f := by
  have ha : ident.alpha = 1 := by apply Complex.ext <;> norm_num [Step.alpha,ident]
  have hv : U ident ident_det vacuum = vacuum := by
    have hz : ‖vacuum - U ident ident_det vacuum‖^2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ),vacuum_positive,ha,norm_one,LinearIsometryEquiv.norm_map,vacuum_norm]
      norm_num
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm
  refine vacuum_total.induction (fun x => U ident ident_det x = x)
    (isClosed_eq (U ident ident_det).continuous continuous_id) ?_ ?_ ?_ ?_ f
  · exact map_zero _
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro c x hx
    simp only [map_smul,hx]
  · rintro ⟨q,p⟩
    dsimp only [orbit]
    rw [covariance,hv]
    simp [ident,Step.top,Step.bot]

theorem U_tendsto_id {m : ι → Step} (hm : ∀ i, (m i).det = 1)
    (ha : Tendsto (fun i => (m i).a) l (𝓝 1))
    (hb : Tendsto (fun i => (m i).b) l (𝓝 0))
    (hc : Tendsto (fun i => (m i).c) l (𝓝 0))
    (hd : Tendsto (fun i => (m i).d) l (𝓝 1)) (f : H) :
    Tendsto (fun i => U (m i) (hm i) f) l (𝓝 f) :=
  by simpa only [U_ident] using U_tendsto hm ident_det ha hb hc hd f

/-- Strong continuity along the exact rescaled Gowdy flow, at every positive time. -/
theorem scaled_strong {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (f : H) :
    Continuous (fun t : Set.Ioi (0:ℝ) => U (scaled k s t) (scaled_det hk hs t.property) f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht : Tendsto (fun u : Set.Ioi (0:ℝ) => u.val) (𝓝 t) (𝓝 t.val) :=
    continuous_subtype_val.tendsto _
  change Tendsto (fun u : Set.Ioi (0:ℝ) => U (scaled k s u) (scaled_det hk hs u.property) f)
    (𝓝 t) (𝓝 (U (scaled k s t) (scaled_det hk hs t.property) f))
  refine U_tendsto (m := fun u : Set.Ioi (0:ℝ) => scaled k s u.val)
    (fun u => scaled_det hk hs u.property) (scaled_det hk hs t.property) ?_ ?_ ?_ ?_ f
  · simpa only [scaled,Function.comp_def] using
      (y_deriv (launch k s 1 0) t.property).continuousAt.tendsto.comp ht
  · simpa only [scaled,Function.comp_def] using
      (y_deriv (launch k s 0 1) t.property).continuousAt.tendsto.comp ht
  · simpa only [scaled,Function.comp_def] using
      (v_deriv (launch k s 1 0) hk t.property).continuousAt.tendsto.comp ht
  · simpa only [scaled,Function.comp_def] using
      (v_deriv (launch k s 0 1) hk t.property).continuousAt.tendsto.comp ht

#print axioms U_ident
#print axioms U_tendsto_id
#print axioms scaled_strong
#print axioms gaussian_tendsto
#print axioms U_tendsto
#print axioms U_joint
end ADM.Gowdy.Weyl
