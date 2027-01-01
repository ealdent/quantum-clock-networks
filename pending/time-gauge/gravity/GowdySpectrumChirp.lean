import GowdySpectrumNormal

/-!
# Realizing the chosen unitary as a dilation and a quadratic phase

The phase is the one already fixed by the Weyl construction. We prove
the formula on the total Weyl orbit and pass to all of L² by almost
everywhere convergence of subsequences.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

namespace Triangular
variable {r : ℝ} (hr : 0 < r) (s : ℝ)


def V : Unitary := U (tri r s) (tri_det hr s)

def scalar := adjustment (tri r s) (tri_det hr s) *
    ((prefactor (1/r^2) : ℂ) / prefactor 1)

def envelope (x : ℝ) := scalar hr s * phase (s*x^2/2)

include hr in
theorem rescale_ae :
    Measure.QuasiMeasurePreserving (fun x : ℝ => x/r) volume volume := by
  have e : (fun x : ℝ => x/r) = (fun x : ℝ => r⁻¹ • x) := by
    funext x
    rw [smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [e]
  exact Measure.quasiMeasurePreserving_smul _ (inv_ne_zero hr.ne')

include hr in
theorem gaussian_shape (q x : ℝ) :
    shape (1/r^2) s (x-r*q) =
      ((prefactor (1/r^2) : ℂ) / prefactor 1) * phase (s*(x-r*q)^2/2) *
        shape 1 0 (x/r-q) := by
  have e : -(1/r^2)*(x-r*q)^2/2 = -(1:ℝ)*(x/r-q)^2/2 := by
    field_simp
  have ep : (prefactor 1:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (prefactor_pos zero_lt_one).ne'
  simp only [shape,e,zero_mul,zero_div,Complex.ofReal_zero,add_zero,Complex.exp_add,phase]
  field_simp

theorem shifted_shape (q p x : ℝ) :
    phase ((s*r*q+1/r*p)*(x-r*q/2)) *
        (adjustment (tri r s) (tri_det hr s) * shape (1/r^2) s (x-r*q)) =
    envelope hr s x * seed q p (x/r) := by
  rw [gaussian_shape hr,seed_formula,envelope,scalar]
  have e : (s*r*q+1/r*p)*(x-r*q/2) + s*(x-r*q)^2/2 =
      s*x^2/2 + p*(x/r-q/2) := by
    field_simp
    ring
  have ee := congrArg phase e
  rw [phase_add,phase_add] at ee
  linear_combination (adjustment (tri r s) (tri_det hr s) *
    ((prefactor (1/r^2) : ℂ) / prefactor 1) * shape 1 0 (x/r-q)) * ee

theorem chosen_ae :
    ⇑(chosen (tri r s) (tri_det hr s)) =ᵐ[volume] fun x =>
      adjustment (tri r s) (tri_det hr s) * shape (1/r^2) s x := by
  let M := tri r s
  have hM := tri_det hr s
  filter_upwards [Lp.coeFn_smul (adjustment M hM) (squeezed M hM),
      gaussian_ae (width M) (shear M) (width_pos M hM)] with x he hx
  change (adjustment M hM • squeezed M hM) x = _
  change squeezed M hM x = _ at hx
  rw [he,Pi.smul_apply,smul_eq_mul,hx]
  simp only [M,tri_width,tri_shear hr]

def agrees (f : H) : Prop :=
  ∀ᵐ x : ℝ ∂volume, V hr s f x = envelope hr s x * f (x/r)

theorem agrees_atom (q p : ℝ) : agrees hr s (W q p Weyl.vacuum) := by
  unfold agrees V
  rw [U_orbit]
  let M := tri r s
  filter_upwards [W_ae (M.top q p) (M.bot q p) (chosen M (tri_det hr s)),
    shift_ae (M.top q p) (chosen_ae hr s),(rescale_ae hr).ae_eq (seed_ae q p)] with x hx hq hf
  change chosen M _ (x-M.top q p) = _ at hq
  change W q p Weyl.vacuum (x/r) = seed q p (x/r) at hf
  rw [hx,action,hq,hf]
  simpa only [M,tri,Step.top,Step.bot,zero_mul,add_zero] using shifted_shape hr s q p x

theorem agrees_closed : IsClosed {f : H | agrees hr s f} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hg
  obtain ⟨a,ha,ea⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have he : Tendsto (fun n => V hr s (f (a n))) atTop (𝓝 (V hr s g)) :=
    (V hr s).continuous.continuousAt.tendsto.comp (hg.comp ha.tendsto_atTop)
  obtain ⟨b,hb,eb⟩ := (tendstoInMeasure_of_tendsto_Lp he).exists_seq_tendsto_ae
  have hh : ∀ᵐ x : ℝ ∂volume, ∀ n, V hr s (f n) x = envelope hr s x * f n (x/r) :=
    ae_all_iff.mpr fun n => hf n
  change agrees hr s g
  unfold agrees
  filter_upwards [(rescale_ae hr).ae ea,eb,hh] with x ex ey ez
  refine tendsto_nhds_unique ey ?_
  exact ((ex.comp hb.tendsto_atTop).const_mul (envelope hr s x)).congr'
    (Eventually.of_forall fun n => (ez (a (b n))).symm)

theorem agrees_all (f : H) : agrees hr s f := by
  refine vacuum_total.induction (agrees hr s) (agrees_closed hr s) ?_ ?_ ?_ ?_ f
  · unfold agrees
    simp
  · intro x y hx hy
    unfold agrees at *
    rw [map_add]
    filter_upwards [hx,hy,Lp.coeFn_add (V hr s x) (V hr s y),
      (rescale_ae hr).ae_eq (Lp.coeFn_add x y)] with t ht hu hv hw
    change (x+y) (t/r) = x (t/r) + y (t/r) at hw
    rw [hv,Pi.add_apply,ht,hu,hw,mul_add]
  · intro c x hx
    unfold agrees at *
    rw [map_smul]
    filter_upwards [hx,Lp.coeFn_smul c (V hr s x),
      (rescale_ae hr).ae_eq (Lp.coeFn_smul c x)] with t ht hv hw
    change (c • x) (t/r) = c * x (t/r) at hw
    rw [hv,Pi.smul_apply,smul_eq_mul,ht,hw,mul_left_comm]
  · exact fun z => agrees_atom hr s z.1 z.2

#print axioms agrees_all
end Triangular
end ADM.Gowdy.Operator.Spectrum
