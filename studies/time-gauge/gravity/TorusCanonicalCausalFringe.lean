import TorusCanonicalCausalUniform

/-! # Recovering the real and imaginary parts of the exchange phase -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}

variable {U V : End} {ω : ℂ} {x : ↥neutral}

/-- The signed mean of the two measured outputs with relative phase ζ. -/
def fringe (U V : End) (ζ : ℂ) (x : ↥neutral) : ℝ := 1 - 2*ev x (effect U V ζ 1)

theorem fringe_mean (hu : U ∈ unitary End) (hv : V ∈ unitary End)
    {ζ : ℂ} (hz : ‖ζ‖ = 1) (hx : ‖x‖ = 1) :
    fringe U V ζ x = ev x (effect U V ζ 0) - ev x (effect U V ζ 1) := by
  have ht := congrArg (ev x) (order_povm hu hv hz).total
  rw [Fin.sum_univ_two,map_add,Pair.Sample.ev_one,hx,one_pow] at ht
  unfold fringe
  linarith

theorem Report.real_part (H : Report U V ω x ε) (hx : ‖x‖ = 1) :
    |fringe U V 1 x - ω.re| < 2*ε := by
  have ha : ‖ω-1‖^2 = 2 - 2*ω.re := by
    have hn := congrArg (fun v : ℝ => v^2) H.unit
    change ‖ω‖^2 = 1^2 at hn
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hn ⊢
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    nlinarith
  have he := H.interference hx (norm_one (α:=ℂ))
  rw [ha,abs_lt] at he
  rw [fringe,abs_lt]
  constructor <;> linarith

theorem Report.imag_part (H : Report U V ω x ε) (hx : ‖x‖ = 1) :
    |fringe U V Complex.I x - ω.im| < 2*ε := by
  have ha : ‖ω-Complex.I‖^2 = 2 - 2*ω.im := by
    have hn := congrArg (fun v : ℝ => v^2) H.unit
    change ‖ω‖^2 = 1^2 at hn
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hn ⊢
    simp only [Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im]
    nlinarith
  have he := H.interference hx Complex.norm_I
  rw [ha,abs_lt] at he
  rw [fringe,abs_lt]
  constructor <;> linarith

theorem Report.dark (H : Report U V 1 x ε) :
    ‖(U*V - V*U) x‖ < ε ∧ ev x (effect U V 1 1) < ε^2/4 := by
  have h := H.gap
  rw [one_smul] at h
  refine ⟨h,?_⟩
  rw [dark_port,one_smul]
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ h (norm_nonneg _) (by decide)) (by norm_num)

theorem Report.bright (H : Report U V (-1) x ε) (hx : ‖x‖ = 1) :
    2 - ε < ‖(U*V - V*U) x‖ ∧ 1 - ε^2/4 < ev x (effect U V 1 1) := by
  constructor
  · have h := (abs_lt.mp (H.commutator hx)).1
    rw [show (-1:ℂ) - 1 = -(2:ℂ) by norm_num,norm_neg,Complex.norm_ofNat] at h
    linarith
  have h := H.gap
  rw [neg_smul,one_smul,sub_neg_eq_add] at h
  have ht := congrArg (ev x) (H.povm (norm_one (α:=ℂ))).total
  rw [Fin.sum_univ_two,map_add,Pair.Sample.ev_one,hx,one_pow] at ht
  have hb : ev x (effect U V 1 0) = ‖(U*V) x + (V*U) x‖^2/4 := by
    rw [born,arm_zero,one_smul,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply,norm_smul,mul_pow,norm_div,norm_one,Complex.norm_ofNat]
    ring
  rw [hb] at ht
  linarith [pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)]

#print axioms fringe_mean
#print axioms Report.real_part
#print axioms Report.imag_part
#print axioms Report.dark
#print axioms Report.bright

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
