import ModularTime.GowRead

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Gaussian
open Complex (I)

/-- A Gaussian Gram kernel. No prior strong differentiability of
the Hilbert-space-valued curve is assumed. -/
def kernel (a b c x y : ℂ) :=
  Complex.exp (a*x^2+b*y^2+c*x*y)

def divided (a b c x y : ℂ) :=
  a*x*dslope Complex.exp 0 (a*x^2)*(b*y*dslope Complex.exp 0 (b*y^2))+
    Complex.exp (a*x^2+b*y^2)*c*dslope Complex.exp 0 (c*x*y)

theorem difference (a b c x y : ℂ) :
    kernel a b c x y-kernel a b c x 0-kernel a b c 0 y+kernel a b c 0 0 =
      x*y*divided a b c x y := by
  have e (z : ℂ) : Complex.exp z=1+z*dslope Complex.exp 0 z := by
    have h := sub_smul_dslope Complex.exp 0 z
    rw [sub_zero,smul_eq_mul,Complex.exp_zero] at h
    linear_combination -h
  simp only [kernel,zero_pow (by decide : 2≠0),mul_zero,zero_mul,add_zero,zero_add,
    Complex.exp_zero]
  rw [Complex.exp_add (a*x^2+b*y^2),e (c*x*y),divided,Complex.exp_add,e (a*x^2),e (b*y^2)]
  ring

theorem continuous_divided (a b c : ℂ) :
    Continuous (fun p : ℂ × ℂ => divided a b c p.1 p.2) := by
  have h : Continuous (dslope Complex.exp 0) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases e : x=0
    · rw [e,continuousAt_dslope_same]
      exact Complex.differentiableAt_exp
    · exact (continuousAt_dslope_of_ne e).mpr Complex.continuous_exp.continuousAt
  unfold divided
  fun_prop

def quotient (f : ℝ → E) (u : ℝ) := u⁻¹ • (f u-f 0)

def Linked (f g : ℝ → E) (c : ℂ) :=
  ∃ a b : ℂ, ∀ u v : ℝ, ⟪f u,g v⟫_ℂ=kernel a b c u v

theorem mixed {f g : ℝ → E} {c : ℂ} (w : Linked f g c) :
    Tendsto (fun p : ℝ × ℝ => ⟪quotient f p.1,quotient g p.2⟫_ℂ)
      ((𝓝[≠] (0:ℝ)) ×ˢ (𝓝[≠] (0:ℝ))) (𝓝 c) := by
  obtain ⟨a,b,m⟩ := w
  have d : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have l := ((continuous_divided a b c).tendsto _).comp
    ((d.comp tendsto_fst).prodMk_nhds (d.comp tendsto_snd))
  have z : divided a b c 0 0=c := by simp [divided,Complex.deriv_exp]
  rw [z] at l
  apply l.congr'
  have r : ∀ᶠ u : ℝ in 𝓝[≠] 0, u≠0 := self_mem_nhdsWithin
  filter_upwards [r.prod_mk r] with p h
  have u : (p.1:ℂ)≠0 := by exact_mod_cast h.1
  have v : (p.2:ℂ)≠0 := by exact_mod_cast h.2
  change divided a b c p.1 p.2=_
  unfold quotient
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,
    inner_sub_left,inner_sub_right,inner_sub_right,m,m,m,m,Complex.conj_ofReal,
    Complex.ofReal_inv,Complex.ofReal_inv,Complex.ofReal_zero]
  rw [show ∀ i j k l : ℂ, i-j-(k-l)=i-j-k+l by intros;ring,difference]
  field_simp
end Gaussian
end ModularTime.Gowdy

