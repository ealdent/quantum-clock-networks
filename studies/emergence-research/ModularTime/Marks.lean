import ModularTime.Gaussian
import ModularTime.Spectral

/-! Duality between finite sums of marked vectors and overlap weights.
The coordinate convention is row b u = bᵀu. -/
namespace ModularTime.Mixed
open Real Finset ClockStationary
open scoped ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype J]

def dot (a b : J → ℂ) := ∑ j, conj (a j)*b j
def combine (s : Finset I) (u : I → J → ℂ) (c : I → ℂ) (j : J) :=
  ∑ i ∈ s, c i * u i j
def sq (s : Finset I) (c : I → ℂ) := ∑ i ∈ s, ‖c i‖^2
def weights (u : I → J → ℂ) (b : J → ℂ) (i : I) := ‖row b (u i)‖^2

theorem nonneg (a : J → ℂ) : 0 ≤ size a := sum_nonneg fun _ _ => sq_nonneg _
theorem nnsq (s : Finset I) (c : I → ℂ) : 0 ≤ sq s c := sum_nonneg fun _ _ => sq_nonneg _
theorem dot_self (a : J → ℂ) : dot a a = (size a : ℂ) := rowsum a

theorem dot_bound (a b : J → ℂ) : ‖dot a b‖^2 ≤ size a * size b := by
  simpa only [dot,size, Complex.norm_conj] using cauchy (fun j => conj (a j)) b

theorem dot_sum (s : Finset I) (u : I → J → ℂ) (c d : I → ℂ) :
    dot (combine s u c) (combine s u d) =
      ∑ i ∈ s, ∑ j ∈ s, conj (c i) * d j * dot (u i) (u j) := by
  conv_rhs => rw [sum_comm]
  simp only [dot,combine,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

theorem row_sum (s : Finset I) (u : I → J → ℂ) (c : I → ℂ) (b : J → ℂ) :
    row b (combine s u c) = ∑ i ∈ s, c i * row b (u i) := by
  simp only [row,combine,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem analyze (s : Finset I) (u : I → J → ℂ) (b : J → ℂ) {L : ℝ}
    (pos : 0 ≤ L) (top : ∀ c, size (combine s u c) ≤ L * sq s c) :
    ∑ i ∈ s, weights u b i ≤ L * size b := by
  let c i := conj (row b (u i))
  let v := ∑ i ∈ s, weights u b i
  have z : sq s c = v := by simp [sq,c,v,weights]
  have g : row b (combine s u c) = (v:ℂ) := by
    rw [row_sum]
    simp only [v,c,weights,cnorm,Complex.ofReal_sum]
  have a : ‖row b (combine s u c)‖^2 ≤ _ := cauchy _ _
  rw [g,Complex.norm_real,Real.norm_eq_abs,sq_abs] at a
  have p : 0 ≤ v := z ▸ nnsq s c
  have y := (top c)
  rw [z] at y
  have l := a.trans (mul_le_mul_of_nonneg_left y (nonneg b))
  rcases p.eq_or_lt with f|f
  · exact f.ge.trans (mul_nonneg pos (nonneg b))
  · exact le_of_mul_le_mul_left (by linarith only [l] : v*v ≤ v*(L*size b)) f

theorem synthesize (s : Finset I) (u : I → J → ℂ) (c : I → ℂ) {L : ℝ}
    (top : ∀ b, ∑ i ∈ s, weights u b i ≤ L * size b) (hl : 0 ≤ L) :
    size (combine s u c) ≤ L * sq s c := by
  let a := combine s u c
  let b := fun j => conj (a j)
  have e : row b a = (size a : ℂ) := rowsum a
  have z : size b = size a := by simp [size,b]
  have h := norm_sum_le s (fun i => c i * row b (u i))
  rw [← row_sum,show combine s u c = a from rfl,e,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (nonneg _)] at h
  simp only [norm_mul] at h
  have t := h.trans (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖c i‖)
    (fun i => ‖row b (u i)‖))
  have d := pow_le_pow_left₀ (nonneg a) t 2
  rw [mul_pow,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at d
  have k := top b
  rw [z] at k
  rcases (nonneg a).eq_or_lt with q|q
  · exact q.ge.trans (mul_nonneg hl (nnsq _ _))
  · apply le_of_mul_le_mul_left _ q
    unfold weights at k
    have z' := mul_le_mul_of_nonneg_left k (nnsq s c)
    change size a * size a ≤ size a * (L * sq s c)
    unfold sq at z' ⊢
    linarith only [d,z']

theorem bessel (s : Finset I) (u : I → J → ℂ) (b : J → ℂ)
    (unit : ∀ i, size (u i) = 1)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dot (u i) (u j) = 0) :
    ∑ i ∈ s, weights u b i ≤ size b := by
  rw [← one_mul (size b)]
  refine analyze s u b (by norm_num) ?_
  intro c
  rw [one_mul]
  apply le_of_eq
  apply Complex.ofReal_injective
  rw [← dot_self,dot_sum,sq,Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi (fun j hj ne => by rw [orth i hi j hj ne.symm,mul_zero])]
  rw [dot_self,unit,Complex.ofReal_one,mul_one,cnorm]

end
end ModularTime.Mixed
