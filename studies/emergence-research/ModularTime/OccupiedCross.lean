import ModularTime.OccupiedRank

open Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Probing
open Finset
namespace Lattice

variable {N r : ℕ} {x : Pair} {h : ℝ} {G : Finset ℕ}

def cut (N : ℕ) (G : Finset ℕ) := univ.filter (fun i : Fin (2*N+1) => i.val ∈ G)

theorem card_cut (N : ℕ) (G : Finset ℕ) : (cut N G).card ≤ G.card := by
  have i : Set.InjOn Fin.val (cut N G : Set (Fin (2*N+1))) :=
    fun _ _ _ _ h => Fin.ext h
  rw [← card_image_of_injOn i]
  apply card_le_card
  intro s hs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  exact (mem_filter.mp hj).2

theorem tail_cross (a : Expansion N r x) (p : 0 < h) (l : 4 ≤ N*h)
    (e : ∀ i ∈ G, 2*i ≤ N) (v : Amplitudes N) (b : ‖v‖ ≤ 2)
    (t : ∀ i : Fin (2*N+1), i.val ∉ G → v i = 0) :
    ‖⟪v,main N h x⟫_ℂ‖^2 ≤ 4*(r*(G.card*h)) := by
  let z := main N h x
  have q : ⟪v,z⟫_ℂ = ∑ i ∈ cut N G, conj (v i) * z i := by
    rw [PiLp.inner_apply]
    symm
    apply (sum_congr rfl (g := fun i => ⟪v i,z i⟫_ℂ) (fun i _ => by
      change (conj (v i):ℂ)*z i = ⟪v i,z i⟫_ℂ
      rw [RCLike.inner_apply,mul_comm])).trans
    apply sum_subset (subset_univ _)
    intro i _ hi
    have u : i.val ∉ G := by simpa [cut] using hi
    rw [t i u,inner_zero_left]
  have q' : ∑ i ∈ cut N G, ‖conj (v i)‖^2 ≤ 4 := by
    simp only [Complex.norm_conj]
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
    rw [← EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg v]
  have w : ∑ i ∈ cut N G, ‖z i‖^2 ≤ r*(G.card*h) := by
    have j := sum_le_card_nsmul (cut N G) (fun i => ‖z i‖^2) (h/2*r)
      (fun i hi => occupied a p l e i (mem_filter.mp hi).2)
    rw [nsmul_eq_mul] at j
    have o : ((cut N G).card:ℝ) ≤ G.card := by exact_mod_cast card_cut N G
    exact j.trans ((mul_le_mul_of_nonneg_right o (by positivity)).trans (by
      linarith [show 0 ≤ (G.card:ℝ)*h*r by positivity]))
  change ‖⟪v,z⟫_ℂ‖^2 ≤ _
  rw [q]
  exact (tensor_CS (fun i => conj (v i)) (fun i => z i) (cut N G)).trans
    (mul_le_mul q' w (by positivity) (by norm_num))

def sites (n D m : ℕ) :=
  univ.image (fun i : Bool × Fin (n+1) => slot n D m i.1 i.2.val)

def ceiling (n D m : ℕ) := 4 * (1+m*(D*n))

theorem cardinality (n D m : ℕ) :
    (sites n D m).card ≤ 2*n+2 := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

theorem geometry {n D m : ℕ} (hd : 4 < D) :
    ∀ i ∈ sites n D m, 2*i ≤ ceiling n D m := by
  intro i hi
  obtain ⟨⟨b,j⟩,_,rfl⟩ := mem_image.mp hi
  have p : label n D b j ≤ D*n := by
    have q : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    cases b
    · simp [label]
      nlinarith
    · have e := Nat.mul_le_mul_left (D-4) q
      simp only [label,↓reduceIte]
      exact (Nat.add_le_add_left e (4*n)).trans_eq (by
        rw [← Nat.add_mul,Nat.add_sub_of_le hd.le])
  have t := Nat.mul_le_mul_left m p
  unfold slot ceiling
  dsimp
  omega

theorem span {n D m : ℕ} (hd : 4 < D) (hn : 0 < n) (hm : 0 < m) :
    4 ≤ ceiling n D m * mesh n m := by
  have z : m*n ≤ m*(D*n) := Nat.mul_le_mul_left _ (by nlinarith)
  have u : 4*(m*n) ≤ ceiling n D m := by unfold ceiling;omega
  unfold mesh
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast u

end Lattice
end ModularTime.Comparison.Probing
end
