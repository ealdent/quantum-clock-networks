import ModularTime.OccupiedCells

open Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Probing
open Finset
namespace Lattice

abbrev Pair := ℕ → ℕ → ℂ
abbrev Amplitudes (N : ℕ) := EuclideanSpace ℂ (Fin (2*N+1))

def main (N : ℕ) (h : ℝ) (x : Pair) : Amplitudes N :=
  WithLp.toLp 2 fun s => scale N h s.val * ∑ i ∈ row N s, x i (s.val-i)

def mass (N : ℕ) (x : Pair) :=
  ∑ s : Fin (2*N+1), ∑ i ∈ row N s, ‖x i (s.val-i)‖^2

def changes (N : ℕ) (G : Finset ℕ) (x y : Pair) :=
  ∀ s, ∀ i ∈ row N s, i ∉ G → s-i ∉ G → y i (s-i) = x i (s-i)

variable {N s : ℕ} {G : Finset ℕ} {h : ℝ} {x y : Pair}

theorem entry (p : 0 < h) (l : 4 ≤ N*h) (e : ∀ i ∈ G, 2*i ≤ N)
    (d : changes N G x y) (s : Fin (2*N+1)) :
    ‖(main N h y - main N h x) s‖^2 ≤
      G.card*h * (∑ i ∈ row N s, ‖(y-x) i (s.val-i)‖^2) := by
  have k : (main N h y - main N h x) s =
      ∑ i ∈ touched N s G, scale N h s * ((y-x) i (s.val-i)) := by
    have m : ∑ i ∈ touched N s G, scale N h s * ((y-x) i (s.val-i)) =
        ∑ i ∈ row N s, scale N h s * ((y-x) i (s.val-i)) := by
      apply sum_subset (filter_subset _ _)
      intro i hi t
      have z : i ∉ G ∧ s.val-i ∉ G := by
        simp [hi] at t
        exact t
      simp [d _ _ hi z.1 z.2]
    rw [m,← mul_sum]
    change scale N h s * (∑ i ∈ row N s, y i (s.val-i)) -
      scale N h s * (∑ i ∈ row N s, x i (s.val-i)) = _
    simp only [Pi.sub_apply,sum_sub_distrib,mul_sub]
  rw [k]
  by_cases t : (touched N s G).Nonempty
  · have a : (∑ _i ∈ touched N s G, ‖scale N h s‖^2) ≤ G.card*h := by
      rw [sum_const,nsmul_eq_mul]
      have w : ((touched N s G).card:ℝ) ≤ 2*(G.card:ℝ) := by
        exact_mod_cast count N s G
      refine (mul_le_mul w (size p l (below e t)) (sq_nonneg _)
        (by positivity)).trans_eq ?_
      ring
    refine (tensor_CS (fun _ => scale N h s) (fun i => (y-x) i (s.val-i))
      (touched N s G)).trans ?_
    exact mul_le_mul a (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)) (by positivity) (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp t,sum_empty,norm_zero]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity

theorem total (p : 0 < h) (l : 4 ≤ N*h) (e : ∀ i ∈ G, 2*i ≤ N)
    (d : changes N G x y) (hxy : mass N (y-x) ≤ 4) :
    ‖main N h y - main N h x‖^2 ≤ 4*(G.card*h) := by
  rw [EuclideanSpace.norm_sq_eq]
  have z := sum_le_sum (s := univ) (fun s _ => entry p l e d s)
  rw [← mul_sum] at z
  rw [mul_comm 4]
  exact z.trans (mul_le_mul_of_nonneg_left hxy (by positivity))

end Lattice
end ModularTime.Comparison.Probing
end
