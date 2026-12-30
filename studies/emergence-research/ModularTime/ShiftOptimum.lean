import ModularTime.ShiftCost

/-! A normalized positive path mode attains the fair-shift bound. -/
namespace ModularTime.Coordination.Path
open Real Finset
noncomputable section
variable {n i : ℕ}

def norm (n : ℕ) := ∑ i ∈ range (n+1), mode n i ^ 2
def vertex (n i : ℕ) := mode n i ^ 2/norm n
def edge (n i : ℕ) := mode n i * mode n (i+1)/(root n*norm n)

theorem norm_pos (n : ℕ) : 0 < norm n := by
  apply sum_pos (fun i h => sq_pos_of_pos (mode_pos h))
  exact ⟨0, by simp⟩

theorem optimal_pair (hn : 0 < n) : Shift n (edge n) (vertex n) := by
  have u := norm_pos n
  have v := root_pos hn
  constructor
  · intro i hi
    obtain ⟨a,b⟩ := edge_members hi
    exact (div_pos (mul_pos (mode_pos a) (mode_pos b)) (mul_pos v u)).le
  · unfold edge
    rw [← Finset.sum_div, equality]
    exact div_self (mul_pos v u).ne'
  · intro f
    have a := eigen n (fun i => mode n i*f i)
    have b : ∑ i ∈ range n, mode n i*mode n (i+1)*(f i+f (i+1)) =
        2*root n*∑ i ∈ range (n+1), mode n i ^ 2*f i := by
      simp only [← mul_assoc, ← sq] at a
      rw [← a]
      refine sum_congr rfl (fun i _ => ?_)
      ring
    unfold edge vertex
    simp only [div_mul_eq_mul_div,← Finset.sum_div]
    rw [b]
    field_simp

theorem optimal_gain (hi : i ∈ range n) :
    gain n (vertex n) i = edge n i := by
  obtain ⟨a,b⟩ := edge_members hi
  unfold gain vertex edge
  rw [sqrt_div (sq_nonneg _), sqrt_div (sq_nonneg _),sqrt_sq (mode_pos a).le,
    sqrt_sq (mode_pos b).le, div_mul_div_comm, ← sq, sq_sqrt (norm_pos _).le]
  ring

theorem sharp (hn : 0 < n) :
    IsLeast {z | ∃ p q, Shift n p q ∧ entropy (n+1) q - entropy n p = z}
      (-log (cos (π/((n:ℝ)+2)))) := by
  have h := optimal_pair hn
  constructor
  · refine ⟨edge n,vertex n,h,?_⟩
    have z : ∑ i ∈ range n, rel (edge n i) (gain n (vertex n) i) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [optimal_gain hi,rel,en,sub_self]
    rw [← difference h hn] at z
    exact eq_neg_of_add_eq_zero_left z
  rintro _ ⟨p,q,k,rfl⟩
  exact lower k hn

end
end ModularTime.Coordination.Path
