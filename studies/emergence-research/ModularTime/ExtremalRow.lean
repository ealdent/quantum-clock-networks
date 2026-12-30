import ModularTime.StrictWeights

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {m n i k : ℕ} {q : ℕ → ℕ → ℝ}


theorem Band.saturate (h : Band m n q) (nm : n < m) (opt : total n q = limit m n)
    (L : m-n ≤ i) (hi : i ≤ n) : rowsum n q i = geometric m n i := by
  have a := (single_le_sum (f := loss m n q) (fun _ _ => loss_pos _ _ _ _)
    (mem_Icc.mpr ⟨L,hi⟩)).trans (h.deficit nm)
  rw [opt,sub_self,mul_zero] at a
  have s := le_antisymm a (loss_pos _ _ _ _)
  rw [loss,div_eq_zero_iff] at s
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (s.resolve_right (geometric_pos L hi).ne'))).symm

def scale (m n i : ℕ) := (weight m n i)⁻¹

theorem slices (nm : n ≤ m) (kn : k ≤ n) :
    cost n (Icc (m-n) k) (scale m n) = cost n (Icc (m-k) n) (fun _ => 1) := by
  simp only [cost,scale,one_pow,one_mul,reflect_sum nm kn]
  exact sum_congr rfl fun i hi =>
    inverse_cost (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans kn)

theorem Band.equality (h : Band m n q) (nm : n < m) (opt : total n q = limit m n)
    (kn : k ≤ n) :
    ∑ i ∈ Icc (m-n) k, ∑ j ∈ Icc (m-k) n, scale m n i * 1 * q i j =
       cost n (Icc (m-k) n) (fun _ => 1) := by
  simp only [cost,one_pow,one_mul,mul_one,reflect_sum nm.le kn (mass n)]
  apply sum_congr rfl
  intro i hi
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  rw [← Finset.mul_sum,h.restrict b,h.saturate nm opt a (b.trans kn),
      ← product_weight a (b.trans kn),scale,inv_mul_cancel_left₀ (weight_pos a (b.trans kn)).ne']


end ModularTime.Horizon

