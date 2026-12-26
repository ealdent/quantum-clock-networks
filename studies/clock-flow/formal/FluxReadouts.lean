import ClockFlow.FluxSettings

/-! Evaluation against arbitrary real populations and arbitrary
antisymmetric spectral coefficients, including mixed states. -/
noncomputable section
namespace ClockFlow.Flux
open scoped ComplexConjugate
open Finset Matrix

def mean (p : Three → ℝ) := (p 0+p 1+p 2)/3
def offset (p : Three → ℝ) := (2/5)*(p 0-mean p)
def current (A : Edge Three) := (Real.sqrt 3/9)*curl A 0 1 2

theorem mass_center (p : Three → ℝ) : weight p P = mean p := by
  rw [weight,Fin.sum_univ_three]
  simp [P,beam_entry,one,mean]
  ring

theorem diag_X (s : Bool) (i : Three) :
    (X s i i).re = (5 + 4 * sign s * (v i).re)/15 := by
  rw [X,beam_entry,Complex.div_ofReal_re,mul_comm,blend_norm]
  simp [Complex.mul_re]
  ring

theorem mass_left (p : Three → ℝ) (s : Bool) : weight p (X s) = load (mean p) (offset p) s := by
  rw [weight,Fin.sum_univ_three]
  simp only [diag_X]
  cases s <;> simp [load,offset,mean,sign,v,root] <;> ring

theorem mass_right (p : Three → ℝ) (s : Bool) : weight p (Y s) = load (mean p) (offset p) s := by
  rw [← mass_left]
  apply sum_congr rfl
  intro i _
  rw [Y_conj,Complex.conj_re]

theorem base_angle (i j : Three) :
    angle P Q i j = (v j * conj (v i)).im/9 := by
  simp only [angle,P,Q,beam_entry,one,map_one,one_mul,Complex.mul_im,
    Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.one_re,Complex.one_im]
  norm_cast
  ring

theorem base_flux {A : Edge Three} (h : Skew A) : flux A P Q = current A := by
  have w : angle P Q 0 1 = Real.sqrt 3/18 := by rw [base_angle]; simp [v,root]; ring
  have t : angle P Q 1 2 = Real.sqrt 3/18 := by
    rw [base_angle]
    change (conj root * conj root).im/9 = _
    rw [← map_mul,root_square,starRingEnd_apply,starRingEnd_apply,star_star]
    unfold root
    dsimp
    ring
  have b : angle P Q 2 0 = Real.sqrt 3/18 := by rw [base_angle]; simp [v,root]; ring
  have z := reverse P_ray.herm v_ray.herm
  rw [flux,current,curl]
  simp only [Fin.sum_univ_three,skew_diag h,h 0 1,h 1 2,h 2 0,
    z 0 1,z 1 2,z 2 0,w,t,b]
  ring

theorem signs (s : Bool) (i j : Three) :
    angle P (X s) i j = 3/5 * angle P Q i j ∧
    angle P (Y s) i j = -(3/5 * angle P Q i j) := by
  have k := congrArg (fun M : Box => (M j i).im) (contrast s)
  simp only [sub_apply,smul_apply,Y_conj,R_conj,Complex.sub_im,Complex.conj_im,
    Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at k
  have u (M : Box) : angle P M i j = (M j i).im/3 := by
    simp only [angle,P,beam_entry,one,map_one,one_mul,Complex.mul_im,
      Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.one_re,Complex.one_im]
    norm_cast
    ring
  rw [u,u,u,Y_conj,Complex.conj_im]
  constructor <;> linarith

theorem sides {A : Edge Three} (h : Skew A) (s : Bool) :
    flux A P (X s) = 3/5 * current A ∧ flux A P (Y s) = -(3/5 * current A) := by
  rw [← base_flux h]
  constructor
  · simp only [flux,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [(signs s i j).1]
    ring
  simp only [flux,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [(signs s i j).2]
  ring

end ClockFlow.Flux
