import TorusSharpHusimiAnalysis

/-! # The scaled graph commutator fixes the cross term for every center -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc neutral law momentum analyze)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

namespace Husimi

variable {h d : ℝ} {i : Fin 5} {x yq yp : ↥neutral}

theorem scaled_comm (hh : h ≠ 0) (hd : d ≠ 0)
    (hq : Scaled (Q i) d x yq) (hp : Scaled (P h i) d⁻¹ x yp) :
    ⟪yp,yq⟫_ℂ - ⟪yq,yp⟫_ℂ = -Complex.I * (h:ℂ) * ⟪x,x⟫_ℂ := by
  obtain ⟨u,hu,rfl⟩ := (scaled_iff hd).mp hq
  obtain ⟨v,hv,rfl⟩ := (scaled_iff (inv_ne_zero hd)).mp hp
  have hn := Complex.ofReal_ne_zero.mpr hd
  simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.ofReal_inv,map_inv₀,
    inv_mul_cancel_left₀ hn,mul_inv_cancel_left₀ hn]
  exact graph_canonical hh hu hv hu hv

private theorem scaled_sym {L : NormalField.Op D} (hL : NormalField.Sym j L)
    (hd : d ≠ 0) (hy : Scaled L d x yq) : ⟪yq,x⟫_ℂ = ⟪x,yq⟫_ℂ := by
  obtain ⟨u,hu,rfl⟩ := (scaled_iff hd).mp hy
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,graph_symmetric hL hu hu]

theorem centered_im (hh : h ≠ 0) (hd : d ≠ 0)
    (hq : Scaled (Q i) d x yq) (hp : Scaled (P h i) d⁻¹ x yp) (q p : ℝ) :
    (⟪yq - (q:ℂ) • x,yp - (p:ℂ) • x⟫_ℂ).im = h * ‖x‖^2 / 2 := by
  have hc := scaled_comm hh hd hq hp
  have he :
      ⟪yp - (p:ℂ) • x,yq - (q:ℂ) • x⟫_ℂ -
        ⟪yq - (q:ℂ) • x,yp - (p:ℂ) • x⟫_ℂ =
          -Complex.I * (h:ℂ) * ⟪x,x⟫_ℂ := by
    simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,scaled_sym (Q_sym i) hd hq,
      scaled_sym (P_sym h i) (inv_ne_zero hd) hp]
    linear_combination hc
  rw [← inner_conj_symm (yp - (p:ℂ) • x) (yq - (q:ℂ) • x)] at he
  have hr : ⟪x,x⟫_ℂ = ((‖x‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  rw [hr] at he
  have hi := congrArg Complex.im he
  simp only [Complex.sub_im,Complex.conj_im,Complex.mul_im,Complex.mul_re,Complex.neg_re,
    Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] at hi
  linarith

/-- The two real coefficients multiplying deviations of position and momentum. -/
def a (ρ : TorusQuantum.Width) : ℝ := ρ.val / Real.sqrt 2
def b (ρ : TorusQuantum.Width) : ℝ := 1 / (Real.sqrt 2 * ρ.val)

def minus (ρ : TorusQuantum.Width) (q p : ↥neutral) :=
  (a ρ:ℂ) • q - (Complex.I * (b ρ:ℂ)) • p

def plus (ρ : TorusQuantum.Width) (q p : ↥neutral) :=
  (a ρ:ℂ) • q + (Complex.I * (b ρ:ℂ)) • p

theorem a_sq (ρ : TorusQuantum.Width) : a ρ ^ 2 = ρ.val^2/2 := by
  rw [a,div_pow,Real.sq_sqrt (by norm_num)]

theorem b_sq (ρ : TorusQuantum.Width) : b ρ ^ 2 = 1/(2*ρ.val^2) := by
  rw [b,div_pow,one_pow,mul_pow,Real.sq_sqrt (by norm_num)]

theorem ab (ρ : TorusQuantum.Width) : a ρ * b ρ = 1/2 := by
  have hr := ρ.property
  rw [a,b,div_mul_div_comm,← mul_assoc,Real.mul_self_sqrt (by norm_num)]
  field_simp

theorem minus_sq (ρ : TorusQuantum.Width) (q p : ↥neutral) :
    ‖minus ρ q p‖^2 = ρ.val^2/2 * ‖q‖^2 + 1/(2*ρ.val^2) * ‖p‖^2 + (⟪q,p⟫_ℂ).im := by
  rw [minus,norm_sub_sq (𝕜:=ℂ),norm_smul,norm_smul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
    sq_abs,sq_abs,a_sq,b_sq,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    RCLike.re_to_complex,← mul_assoc (a ρ : ℂ),mul_left_comm (a ρ : ℂ) Complex.I,
    ← Complex.ofReal_mul,ab]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem gap (ρ : TorusQuantum.Width) (q p : ↥neutral) :
    ‖minus ρ q p‖^2 = ‖plus ρ q p‖^2 + 2 * (⟪q,p⟫_ℂ).im := by
  have h := minus_sq ρ q (-p)
  rw [minus,smul_neg,sub_neg_eq_add,norm_neg,inner_neg_right,Complex.neg_im] at h
  rw [minus_sq,plus,h]
  ring

#print axioms centered_im
#print axioms minus_sq
#print axioms gap
end Husimi

end ADM.Quantum.Sharp.Free
