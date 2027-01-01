import ClockFlow.Endless

/-! A finite quadrature for the uniform angular measure. This proof
uses a real telescoping sum and avoids any limiting spectral choice. -/
noncomputable section
namespace ClockFlow.Quadrature
open Real Distance Finset Sustained
variable {n j k : ℕ}

def node (n j : ℕ) := cos (((j:ℝ)+1/2)*π/n)
def mean (n : ℕ) (f : ℝ → ℝ) := (∑ j ∈ range n, f (node n j))/n

theorem inside (n j : ℕ) : |node n j| ≤ 1 := abs_cos_le_one _

theorem angular (p : 0 < k) (h : k < 2*n) : mean n (wave k) = 0 := by
  have e : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let δ := (k:ℝ)*π/n
  have u : 0 < δ/2 := by unfold δ; positivity
  have v : δ/2 < π := by
    unfold δ
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),div_lt_iff₀ e]
    have l : (k:ℝ) < 2*n := by exact_mod_cast h
    linarith [mul_lt_mul_of_pos_right l pi_pos]
  let t := fun j : ℕ => sin (j*δ)
  have g (j : ℕ) : 2*sin (δ/2)*wave k (node n j) = t (j+1)-t j := by
    rw [node,on_circle,show (k:ℝ)*(((j:ℝ)+1/2)*π/n) = (j:ℝ)*δ+δ/2 by unfold δ; ring]
    unfold t
    rw [show (↑(j+1:ℕ):ℝ)*δ = (j:ℝ)*δ+δ/2+δ/2 by push_cast; ring]
    conv_rhs => rhs; rw [show (j:ℝ)*δ = (j:ℝ)*δ+δ/2-δ/2 by ring]
    rw [sin_add,sin_sub]
    ring
  have l : t n = 0 := by
    unfold t δ
    rw [mul_div_cancel₀ _ e.ne',sin_nat_mul_pi]
  have a : t 0 = 0 := by simp [t]
  rw [mean]
  apply (div_eq_zero_iff).mpr
  left
  apply mul_left_cancel₀ (mul_pos two_pos (sin_pos_of_pos_of_lt_pi u v)).ne'
  simp only [mul_sum,g,sum_range_sub,l,a,sub_zero,mul_zero]

theorem const (p : 0 < n) : mean n (wave 0) = 1 := by
  have a : (0:ℝ) < n := by exact_mod_cast p
  simp [mean,wave,a.ne']

theorem cross (h : j+k < 2*n) :
    mean n (fun x => wave j x * wave k x) =
      ((if j = k then 1 else 0)+(if j+k = 0 then 1 else 0))/2 := by
  have u : 0 < n := by omega
  have z : ∀ a b, a+b < 2*n → a ≤ b →
      mean n (fun x => wave a x * wave b x) =
        ((if a = b then 1 else 0)+(if a+b = 0 then 1 else 0))/2 := by
    intro a b p l
    have g (i : ℕ) : wave a (node n i)*wave b (node n i) =
        (wave (b-a) (node n i)+wave (a+b) (node n i))/2 := by
      have c := product_wave (inside n i) a (b-a)
      rwa [Nat.add_sub_of_le l,show 2*a+(b-a) = a+b by omega,mul_comm] at c
    have m (r : ℕ) (t : r < 2*n) : mean n (wave r) = if r = 0 then 1 else 0 := by
      split
      · subst r; exact const u
      exact angular (by omega) t
    simp only [← show b-a=0 ↔ a=b by omega]
    rw [← m (b-a) (by omega),← m (a+b) p]
    simp only [mean,g,← sum_div,sum_add_distrib]
    ring
  rcases le_total j k with a|a
  · exact z _ _ h a
  simp_rw [mul_comm (wave j _),eq_comm (a := j),Nat.add_comm j k]
  exact z _ _ (by omega) a

end ClockFlow.Quadrature
