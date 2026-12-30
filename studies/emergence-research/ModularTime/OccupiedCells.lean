import ModularTime.DistantLimit

open Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Probing
open Finset
namespace Lattice

def row (N s : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun i => i < s ∧ s-i ≤ N

def touched (N s : ℕ) (G : Finset ℕ) :=
  (row N s).filter fun i => i ∈ G ∨ s-i ∈ G

def factor (N : ℕ) (h : ℝ) (s : ℕ) : ℝ :=
  if s ≤ N then h/(2+((s-1:ℕ):ℝ)*h) else 1/((2*N+1-s:ℕ):ℝ)

def scale (N : ℕ) (h : ℝ) (s : ℕ) : ℂ := ↑(Real.sqrt (factor N h s))

variable {N s : ℕ} {G : Finset ℕ} {h : ℝ}

theorem count (N s : ℕ) (G : Finset ℕ) : (touched N s G).card ≤ 2*G.card := by
  have b : touched N s G ⊆ G ∪ G.image (fun i => s-i) := by
    intro i hi
    rcases mem_filter.mp hi with ⟨v,z|z⟩
    · exact mem_union_left _ z
    · have a := (mem_filter.mp v).2.1
      exact mem_union_right _ (mem_image.mpr ⟨s-i,z,by omega⟩)
  have t := (card_le_card b).trans (card_union_le _ _)
  exact t.trans (by rw [two_mul];exact Nat.add_le_add_left card_image_le _)

theorem below (e : ∀ i ∈ G, 2*i ≤ N) (t : (touched N s G).Nonempty) :
    2*s ≤ 3*N := by
  obtain ⟨i,hi⟩ := t
  obtain ⟨v,p⟩ := mem_filter.mp hi
  obtain ⟨b,a⟩ := mem_filter.mp v
  rw [mem_Icc] at b
  rcases p with j|j
  · have := e _ j
    omega
  · have := e _ j
    omega

theorem factor_pos (N s : ℕ) (p : 0 < h) : 0 ≤ factor N h s := by
  unfold factor
  split <;> positivity

theorem size (p : 0 < h) (l : 4 ≤ N*h) (a : 2*s ≤ 3*N) :
    ‖scale N h s‖^2 ≤ h/2 := by
  rw [scale,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (factor_pos _ _ p)]
  unfold factor
  split
  · apply div_le_div_of_nonneg_left p.le (by norm_num)
    exact le_add_of_nonneg_right (by positivity)
  · have b : 0 < 2*N+1-s := by omega
    have f : (N:ℝ) ≤ 2*((2*N+1-s:ℕ):ℝ) := by
      exact_mod_cast (show N ≤ 2*(2*N+1-s) by omega)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right f p.le]

theorem tensor_CS {I : Type*} (a b : I → ℂ) (U : Finset I) :
    ‖∑ i ∈ U, a i * b i‖^2 ≤
      (∑ i ∈ U, ‖a i‖^2) * (∑ i ∈ U, ‖b i‖^2) := by
  have f := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le U (fun i => a i*b i)) 2
  simp only [norm_mul] at f
  exact f.trans (sum_mul_sq_le_sq_mul_sq U (fun i => ‖a i‖) fun i => ‖b i‖)

end Lattice
end ModularTime.Comparison.Probing
end
