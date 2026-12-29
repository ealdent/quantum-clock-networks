import GowdyPairMeasure

/-! # The coherent-state rotation is the coordinate pullback on all of L² -/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open Real

def radius (x : ℝ × ℝ) := x.1^2 + x.2^2

def radial (u s d : ℝ) : ℂ :=
  (prefactor u:ℂ)^2 *
    Complex.exp (((-u*d/2:ℝ):ℂ) + ((s*d/2:ℝ):ℂ)*Complex.I)

theorem radial_eq (u s : ℝ) (x : ℝ × ℝ) :
    shape u s x.1 * shape u s x.2 = radial u s (radius x) := by
  rw [shape,shape,radial,mul_mul_mul_comm,← sq,← Complex.exp_add]
  congr 2
  unfold radius
  push_cast
  ring

theorem gaussian₂_ae (u s : ℝ) (hu : 0 < u) :
    ⇑(ket₂ (gaussian u s hu) (gaussian u s hu)) =ᵐ[volume.prod volume]
      fun x => radial u s (radius x) := by
  have hv := gaussian_ae u s hu
  have hf : (fun z : ℝ × ℝ => gaussian u s hu z.1) =ᵐ[volume.prod volume]
      fun z => shape u s z.1 := Measure.quasiMeasurePreserving_fst.ae_eq_comp hv
  have hs : (fun z : ℝ × ℝ => gaussian u s hu z.2) =ᵐ[volume.prod volume]
      fun z => shape u s z.2 := Measure.quasiMeasurePreserving_snd.ae_eq_comp hv
  filter_upwards [ket₂_ae (gaussian u s hu) (gaussian u s hu),hf,hs] with x hx ha hb
  rw [hx,ha,hb,radial_eq]

private def displaced (z : Label) (x : ℝ × ℝ) :=
  phase (z.p*(x.1-z.q/2)+z.s*(x.2-z.r/2)) *
    radial 1 0 ((x.1-z.q)^2+(x.2-z.r)^2)

private theorem displaced_ae (z : Label) : ⇑(coherent z) =ᵐ[volume.prod volume] displaced z := by
  have hv : ⇑vacuum =ᵐ[volume] shape 1 0 := gaussian_ae 1 0 zero_lt_one
  have h (q p : ℝ) : ⇑(W q p vacuum) =ᵐ[volume] fun t =>
      phase (p*(t-q/2))*shape 1 0 (t-q) := by
    filter_upwards [W_ae q p vacuum,shift_ae q hv] with t ht hh
    rw [ht,action,hh]
  have hf := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae_eq_comp (h z.q z.p)
  have hs := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae_eq_comp (h z.r z.s)
  filter_upwards [ket₂_ae (W z.q z.p vacuum) (W z.r z.s vacuum),hf,hs] with x hx ha hb
  simp only [Function.comp_apply] at ha hb
  rw [coherent,hx,ha,hb,mul_mul_mul_comm,← phase_add]
  rw [radial_eq 1 0 (x.1-z.q,x.2-z.r)]
  rfl

private theorem displaced_rotation (θ : ℝ) (z : Label) (x : ℝ × ℝ) :
    displaced (Label.rot θ z) x = displaced z (rotation (-θ) x) := by
  simp only [displaced,Label.rot,rotation,sin_neg,cos_neg,neg_neg]
  congr 2
  · linear_combination -(z.p*z.q+z.s*z.r)/2 * sin_sq_add_cos_sq θ
  · linear_combination (z.q^2+z.r^2-x.1^2-x.2^2) * sin_sq_add_cos_sq θ

private def pull (θ : ℝ) : H₂ →ₗᵢ[ℂ] H₂ :=
  Lp.compMeasurePreservingₗᵢ ℂ (rotation (-θ)) (rotation_preserving (-θ))

private theorem pull_ae (θ : ℝ) (f : H₂) :
    ⇑(pull θ f) =ᵐ[volume.prod volume] fun x => f (rotation (-θ) x) :=
  Lp.coeFn_compMeasurePreserving f (rotation_preserving (-θ))

theorem R_ae (θ : ℝ) (f : H₂) :
    ⇑(R θ f) =ᵐ[volume.prod volume] fun x => f (rotation (-θ) x) := by
  have he : R θ f = pull θ f := by
    refine coherent_total.induction (fun v => R θ v = pull θ v)
      (isClosed_eq (R θ).continuous (pull θ).continuous) ?_ ?_ ?_ ?_ f
    · simp
    · intro x y hx hy
      rw [map_add,map_add,hx,hy]
    · intro c x hx
      rw [map_smul,map_smul,hx]
    · intro z
      rw [R_coherent]
      apply Lp.ext
      filter_upwards [displaced_ae (Label.rot θ z),pull_ae θ (coherent z),
        (rotation_preserving (-θ)).quasiMeasurePreserving.ae_eq_comp (displaced_ae z)]
        with x ha hb hc
      simp only [Function.comp_apply] at hc
      rw [ha,hb,hc,displaced_rotation]
  rw [he]
  exact pull_ae θ f

theorem R_radial (θ : ℝ) (f : H₂) (g : ℝ → ℂ)
    (hg : ⇑f =ᵐ[volume.prod volume] fun x => g (radius x)) : R θ f = f := by
  apply Lp.ext
  filter_upwards [R_ae θ f,(rotation_preserving (-θ)).quasiMeasurePreserving.ae_eq_comp hg,
    hg] with x ha hb hc
  simp only [Function.comp_apply] at hb
  rw [ha,hb,hc,radius,rotation_radius]
  rfl

#print axioms gaussian₂_ae
#print axioms R_ae
#print axioms R_radial
end ADM.Gowdy.Weyl
