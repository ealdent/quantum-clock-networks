import SignalInfo.Extension.DetOrder

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

def triple (X : CMat (Fin 3)) := X 0 1 * X 1 2 * X 2 0

variable {X : CMat (Fin 3)}

/-- Isolate the only phase-sensitive term. -/
theorem tripleDet (h : X.IsHermitian) (t : ℝ) :
    let a := fun i => (X i i).re + t
    (shiftI t X).det.re = a 0 * a 1 * a 2 - a 0 * ‖X 1 2‖^2 -
      a 1 * ‖X 2 0‖^2 - a 2 * ‖X 0 1‖^2 + 2*(triple X).re := by
  have d (i) : (X i i).im = 0 := by
    have z := congrArg Complex.im (h.apply i i)
    simp only [Complex.star_def,Complex.conj_im] at z
    linarith
  have r (i j) : X j i = star (X i j) := (h.apply j i).symm
  intro a
  simp only [shiftI,det_fin_three,Matrix.add_apply,Matrix.smul_apply,one_apply,
    show (0 : Fin 3) ≠ 1 by decide,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide,show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
    if_false,if_true,smul_zero,add_zero,Complex.real_smul,mul_one]
  rw [r 0 1,r 1 2,r 2 0]
  simp only [a,triple,Complex.sq_norm,Complex.normSq_apply,Complex.star_def,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.conj_re,Complex.conj_im,d,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem twoWeights {a b c : ℝ} (s : a+b+c = 1) (z : a*b*c = 0)
    (m : (a+1)*(b+1)*(c+1) = 20/9) (f : ℝ → ℝ) :
    f a + f b + f c = f (2/3) + f (1/3) + f 0 := by
  have pair (x y : ℝ) (l : x+y = 1) (k : (x+1)*(y+1) = 20/9) :
      f x + f y = f (2/3) + f (1/3) := by
    have e : (x-2/3)*(x-1/3) = 0 := by nlinarith [congrArg (x * ·) l]
    rcases mul_eq_zero.mp e with u|u
    · rw [show x = 2/3 by linarith,show y = 1/3 by linarith]
    rw [show y = 2/3 by linarith,show x = 1/3 by linarith,add_comm]
  rcases mul_eq_zero.mp z with u|u
  · rcases mul_eq_zero.mp u with v|v
    · subst a
      rw [← pair b c (by linarith) (by linarith)]
      ring
    subst b
    rw [← pair a c (by linarith) (by linarith)]
    ring
  subst c
  rw [pair a b (by linarith) (by linarith)]

def twoEntropy := Real.log 3 - 2/3 * Real.log 2

theorem twoSpectrum (a : X.PosSemidef) (s : X.trace = 1)
    (z : (shiftI 0 X).det.re = 0) (k : (shiftI 1 X).det.re = 20/9) :
    (∀ f : ℝ → ℝ, ∑ i, f (a.isHermitian.eigenvalues i) = f (2/3) + f (1/3) + f 0) ∧
    vNEntropy a.isHermitian = twoEntropy := by
  have tr := spectrum_sum a.isHermitian s
  rw [shiftedDet a.isHermitian,Fin.prod_univ_three] at z k
  simp only [add_zero] at z
  rw [Fin.sum_univ_three] at tr
  have e := twoWeights tr z k
  constructor
  · intro f; rw [Fin.sum_univ_three,e]
  rw [vNEntropy,Fin.sum_univ_three,e (fun x => x * Real.log x),twoEntropy,
    Real.log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
    one_div,Real.log_inv,zero_mul]
  ring

theorem thirds_sum : ∑ i, third i = 1 := by norm_num [third,Fin.sum_univ_three]

end SignalRead.Extension
