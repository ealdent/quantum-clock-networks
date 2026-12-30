import ModularTime.OccupiedInterior

open Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Probing
open Finset
namespace Lattice

/-- A Schmidt expansion restricted to the two positive coordinates.
Orthogonality of the factors is unnecessary once the weight bounds hold. -/
structure Expansion (N r : ℕ) (x : Pair) where
  a : Fin r → ℂ
  b : Fin r → ℕ → ℂ
  c : Fin r → ℕ → ℂ
  square : ∑ i, ‖a i‖^2 ≤ 1
  column : ∀ j, ∑ i ∈ Icc 1 N, ‖b j i‖^2 ≤ 1
  column' : ∀ j, ∑ i ∈ Icc 1 N, ‖c j i‖^2 ≤ 1
  entries : ∀ i ∈ Icc 1 N, ∀ k ∈ Icc 1 N,
    x i k = ∑ j, a j * (b j i * c j k)

variable {N r s : ℕ} {x : Pair} {h : ℝ} {G : Finset ℕ}

theorem single_row {b c : ℕ → ℂ}
    (p : ∑ i ∈ Icc 1 N, ‖b i‖^2 ≤ 1)
    (q : ∑ i ∈ Icc 1 N, ‖c i‖^2 ≤ 1) (s : ℕ) :
    ‖∑ i ∈ row N s, b i * c (s-i)‖^2 ≤ 1 := by
  have u : ∑ i ∈ row N s, ‖b i‖^2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans p
  have v : ∑ i ∈ row N s, ‖c (s-i)‖^2 ≤ 1 := by
    have a : Set.InjOn (fun i => s-i) (row N s : Set ℕ) := by
      intro i hi j hj e
      have f := (mem_filter.mp hi).2.1
      have g := (mem_filter.mp hj).2.1
      change s-i=s-j at e
      omega
    rw [← sum_image (f := fun i => ‖c i‖^2) a]
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans q
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have f := (mem_filter.mp hj).2
    exact mem_Icc.mpr ⟨by omega,f.2⟩
  apply (tensor_CS b (fun i => c (s-i)) (row N s)).trans
  exact (mul_le_mul u v (by positivity) (by norm_num)).trans_eq (one_mul _)

theorem Expansion.amplitude (a : Expansion N r x) (s : ℕ) :
    ‖∑ i ∈ row N s, x i (s-i)‖^2 ≤ r := by
  have eq : ∑ i ∈ row N s, x i (s-i) =
      ∑ j, a.a j * ∑ i ∈ row N s, a.b j i * a.c j (s-i) := by
    simp only [mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl (fun i hi => ?_)
    obtain ⟨p,q⟩ := mem_filter.mp hi
    exact a.entries i p _ (mem_Icc.mpr ⟨by omega,q.2⟩)
  rw [eq]
  apply (tensor_CS a.a (fun j => ∑ i ∈ row N s, a.b j i * a.c j (s-i)) univ).trans
  apply (mul_le_of_le_one_left (by positivity) a.square).trans
  have z := sum_le_sum (s := univ) (fun j _ => single_row (a.column j) (a.column' j) s)
  simpa using z

theorem occupied (a : Expansion N r x) (p : 0 < h) (l : 4 ≤ N*h)
    (e : ∀ i ∈ G, 2*i ≤ N) (s : Fin (2*N+1)) (g : s.val ∈ G) :
    ‖main N h x s‖^2 ≤ h/2*r := by
  change ‖scale N h s * (∑ i ∈ row N s, x i (s.val-i))‖^2 ≤ _
  rw [norm_mul,mul_pow]
  have t := e _ g
  exact mul_le_mul (size p l (by omega)) (a.amplitude _) (sq_nonneg _) (by positivity)

end Lattice
end ModularTime.Comparison.Probing
end
