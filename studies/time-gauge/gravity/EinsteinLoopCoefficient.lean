import EinsteinLoopCoercive

/-! # Exact coefficients of the local phase series -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t c : ℝ} {u f : ℝ → ℂ}

/-- Contribution of derivative order `n` to the imaginary Dyson phase. -/
def cost (s t c : ℝ) (f : ℝ → ℂ) (g : Triad) (n : ℕ) :=
  -(subtraction s t c f g (n+1) - subtraction s t c f g n).im

theorem face_incr (s t c : ℝ) (T : Triple) (u v : ℝ → ℂ) (n : ℕ) :
    (face s t c T.sum u v (n+1) - face s t c T.sum u v n) *
        ((T.sum:ℂ)*Complex.I)^(n+1) = (-1:ℂ)^n * contact s t c u (jet c v n) := by
  have hz := mul_ne_zero T.ne Complex.I_ne_zero
  have recu (w : ℝ → ℂ) (k : ℕ) :
      face s t c T.sum u w (k+1) =
      (contact s t c u w - face s t c T.sum u (step c w) k) / ((T.sum:ℂ)*Complex.I) := rfl
  induction n generalizing v with
  | zero =>
    simp only [Nat.zero_add,face,jet,sub_zero,pow_one,pow_zero,one_mul,div_mul_cancel₀ _ hz]
  | succ n ih =>
    rw [recu v (n+1),recu v n,← sub_div,pow_succ _ (n+1),mul_comm (_ ^ (n+1) : ℂ),← mul_assoc]
    rw [div_mul_cancel₀ _ hz,show ∀ a b d : ℂ, a-b-(a-d) = -(b-d) from by intros; ring,
      neg_mul,ih,step_jet,pow_succ]
    ring

theorem subtraction_incr (s t c : ℝ) (f : ℝ → ℂ) (g : Triad) (n : ℕ) :
    (subtraction s t c f g (n+1) - subtraction s t c f g n) *
        ((↑(frequencies g).sum:ℂ)*Complex.I)^(n+1) =
    density c g * ((-1:ℂ)^n * contact s t c (slow c f g) (jet c (slow c f g) n)) := by
  rw [subtraction,subtraction,← mul_sub,mul_assoc,face_incr]

theorem cost_even (h : Bump s t f) (hc : c ≠ 0) (g : Triad) (n : ℕ) :
    cost s t c f g (n+n) * (frequencies g).sum^(n+n+1) =
    density c g * mass s t c (jet c (slow c f g) n) := by
  have hv := (slow_control h hc).bump g
  have he := contact_even hv c 0 n
  rw [Nat.zero_add,show jet c (slow c f g) 0 = slow c f g from rfl] at he
  have H := subtraction_incr s t c f g (n+n)
  have hei : Complex.I ^ (n+n+1) = (-1:ℂ)^n * Complex.I := by
    rw [pow_succ,← two_mul,pow_mul,Complex.I_sq]
  have heo : (-1:ℂ)^(n+n) = 1 := by rw [← two_mul,pow_mul]; simp
  rw [mul_pow,hei,heo,one_mul,he] at H
  have A : (subtraction s t c f g (n+n+1) - subtraction s t c f g (n+n)) *
      ((↑(frequencies g).sum:ℂ)^(n+n+1)*Complex.I) =
      density c g * (mass s t c (jet c (slow c f g) n) : ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero n (show (-1:ℂ) ≠ 0 by norm_num))
    convert H using 1 <;> ring
  have B := congrArg Complex.re A
  rw [← Complex.ofReal_pow] at B
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im] at B
  unfold cost
  linarith

def fifth (s t c : ℝ) (u v : ℝ → ℂ) : ℝ := -(contact s t c u (jet c v 5)).im

theorem cost_five (s t c : ℝ) (f : ℝ → ℂ) (g : Triad) :
    cost s t c f g 5 * (frequencies g).sum^6 =
      density c g * fifth s t c (slow c f g) (slow c f g) := by
  have H := subtraction_incr s t c f g 5
  have hi : Complex.I ^ (5+1) = -1 := by rw [show 5+1=2*3 by rfl,pow_mul,Complex.I_sq]; norm_num
  rw [mul_pow,hi,show (-1:ℂ)^5 = -1 by norm_num,← Complex.ofReal_pow] at H
  have B := congrArg Complex.im H
  simp only [mul_neg,neg_mul,one_mul,mul_one,Complex.neg_im,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,zero_mul,add_zero,zero_add] at B
  unfold cost fifth
  rw [neg_mul,mul_neg]
  exact B

#print axioms subtraction_incr
#print axioms cost_even
#print axioms cost_five
end ADM.Quantum.HJ.TensorCubic.Loop
