import GowdyUVStep
import Mathlib.MeasureTheory.Function.L2Space

/-! # One real Schrödinger coordinate and the Weyl cocycle

The translations and modulations act on equivalence classes for
Lebesgue measure. The phase convention is symmetric in position and
momentum displacement.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

abbrev H := Lp ℂ 2 (volume : Measure ℝ)
abbrev Unitary := H ≃ₗᵢ[ℂ] H

def phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ) * Complex.I)

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,phase,phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_cont : Continuous phase := by unfold phase; fun_prop

theorem phase_star (x : ℝ) : star (phase x) = phase (-x) := by
  simp [phase,← Complex.exp_conj]

theorem shift_ae {α : Type*} (q : ℝ) {f g : ℝ → α} (he : f =ᵐ[volume] g) :
    (fun x => f (x-q)) =ᵐ[volume] fun x => g (x-q) :=
  (measurePreserving_sub_right volume q).quasiMeasurePreserving.ae_eq_comp he

def action (q p : ℝ) (f : H) (x : ℝ) := phase (p*(x-q/2))*f (x-q)

theorem action_mem (q p : ℝ) (f : H) : MemLp (action q p f) 2 volume := by
  have h := (Lp.memLp f).comp_measurePreserving (measurePreserving_sub_right volume q)
  have hc : Continuous (fun x : ℝ => phase (p*(x-q/2))) :=
    phase_cont.comp (continuous_const.mul (continuous_id.sub continuous_const))
  apply h.mono (hc.aestronglyMeasurable.mul h.1)
  exact ae_of_all _ fun x => by simp only [Pi.mul_apply,norm_mul,phase_norm,one_mul,Function.comp_apply,le_refl]

private def shift (q p : ℝ) : H → H := fun f => (action_mem q p f).toLp _

private theorem shift_action (q p : ℝ) (f : H) : ⇑(shift q p f) =ᵐ[volume] action q p f :=
  (action_mem q p f).coeFn_toLp

private def linearShift (q p : ℝ) : H →ₗᵢ[ℂ] H where
  toFun := shift q p
  map_add' f g := by
    apply Lp.ext
    filter_upwards [shift_action q p (f+g), Lp.coeFn_add (shift q p f) (shift q p g),
      shift_action q p f,shift_action q p g,shift_ae q (Lp.coeFn_add f g)] with x hx ha hf hg he
    simp only [hx,ha,Pi.add_apply,hf,hg,action,he,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [shift_action q p (c • f), Lp.coeFn_smul c (shift q p f),
      shift_action q p f,shift_ae q (Lp.coeFn_smul c f)] with x hx ha hf he
    simp only [RingHom.id_apply,hx,ha,Pi.smul_apply,hf,action,he,smul_eq_mul]
    ring
  norm_map' f := by
    change ‖shift q p f‖ = ‖f‖
    rw [Lp.norm_def,Lp.norm_def,← eLpNorm_comp_measurePreserving (Lp.memLp f).1
      (measurePreserving_sub_right volume q)]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [shift_action q p f] with x hx
    simp only [hx,action,norm_mul,phase_norm,one_mul,Function.comp_apply]

private theorem shift_zero (f : H) : shift 0 0 f = f := by
  apply Lp.ext
  filter_upwards [shift_action 0 0 f] with x hx
  simp only [hx,action,zero_mul,phase_zero,one_mul,sub_zero]

private theorem shift_mul (q p r s : ℝ) (f : H) :
    shift q p (shift r s f) = phase ((p*r-q*s)/2) • shift (q+r) (p+s) f := by
  apply Lp.ext
  filter_upwards [shift_action q p (shift r s f),shift_ae q (shift_action r s f),
    Lp.coeFn_smul (phase ((p*r-q*s)/2)) (shift (q+r) (p+s) f),
    shift_action (q+r) (p+s) f] with x hx he ha hf
  simp only [hx,ha,Pi.smul_apply,hf,action,he,smul_eq_mul,← mul_assoc,← phase_add,sub_sub]
  rw [show p*(x-q/2)+s*(x-(q+r/2)) = (p*r-q*s)/2+(p+s)*(x-(q+r)/2) by ring]

def W (q p : ℝ) : Unitary :=
  LinearIsometryEquiv.ofSurjective (linearShift q p) (by
    intro f
    refine ⟨shift (-q) (-p) f, ?_⟩
    change shift q p _ = _
    rw [shift_mul,show (p * -q - q * -p)/2 = 0 by ring,phase_zero,one_smul,
      add_neg_cancel,add_neg_cancel,shift_zero])

theorem W_ae (q p : ℝ) (f : H) : ⇑(W q p f) =ᵐ[volume] action q p f :=
  shift_action q p f

theorem W_zero (f : H) : W 0 0 f = f := shift_zero f

theorem W_mul (q p r s : ℝ) (f : H) :
    W q p (W r s f) = phase ((p*r-q*s)/2) • W (q+r) (p+s) f := shift_mul _ _ _ _ _

theorem W_inv (q p : ℝ) (f : H) : W (-q) (-p) (W q p f) = f := by
  rw [W_mul,show (-p*q- -q*p)/2 = 0 by ring,phase_zero,one_smul,
    neg_add_cancel,neg_add_cancel,W_zero]

theorem W_gram (q p r s : ℝ) (f g : H) :
    ⟪W q p f, W r s g⟫_ℂ = phase ((q*s-p*r)/2) * ⟪f,W (r-q) (s-p) g⟫_ℂ := by
  rw [← (W (-q) (-p)).inner_map_map, W_inv,W_mul,inner_smul_right]
  rw [show (-p*r- -q*s)/2 = (q*s-p*r)/2 by ring,
    show -q+r = r-q by ring,show -p+s = s-p by ring]

#print axioms W
#print axioms W_ae
#print axioms W_mul
#print axioms W_gram
end ADM.Gowdy.Weyl
