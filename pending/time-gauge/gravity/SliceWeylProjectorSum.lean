import SliceWeylProjectorBase

/-! # Completeness from trace and positivity, without assuming a basis expansion -/
noncomputable section
namespace ADM.Slice.Tidal.Projector
open Quantum
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {k : Vec ℝ} {A B : Tensor ℝ}

theorem TT.left (h : TT k A) (i j : I) : ∑ m, P k i m * A m j = A i j := by
  rw [P_apply,h.2.2,mul_zero,sub_zero]

theorem TT.right (h : TT k A) (i j : I) : ∑ m, P k j m * A i m = A i j := by
  simp only [h.1 i _,h.left]

theorem TT.outer_pair (h : TT k A) (i j : I) :
    pair (outer (P k i) (P k j)) A = A i j := by
  simp only [pair,outer,mul_assoc,← Finset.mul_sum,h.right,h.left]

theorem TT.trace_pair (h : TT k A) : pair (P k) A = 0 := by
  simp only [pair,h.right]
  exact h.2.1

theorem reproduce (h : TT k A) (i j : I) : pair (piTT k i j) A = A i j := by
  have e : piTT k i j = (1/2:ℝ) •
      (outer (P k i) (P k j) + outer (P k j) (P k i) - P k i j • P k) := by
    funext m n
    simp only [piTT,outer,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [e,pair_comm,pair_mul,pair_sub,pair_add,pair_mul,pair_comm A (P k),h.trace_pair,
    pair_comm A (outer _ _),pair_comm A (outer _ _),h.outer_pair,h.outer_pair,h.1 i j]
  ring

/-- The normalization is the real tensor convention used by LatticeTT. -/
structure Ortho (k : Vec ℝ) (A B : Tensor ℝ) : Prop where
  first : TT k A
  second : TT k B
  normA : pair A A = 2
  normB : pair B B = 2
  perp : pair A B = 0

private def remainder (k : Vec ℝ) (A B : Tensor ℝ) (i j : I) :=
  piTT k i j - (A i j / 2) • A - (B i j / 2) • B

private theorem remainder_norm (hk : k ≠ 0) (h : Ortho k A B) (i j : I) :
    pair (remainder k A B i j) (remainder k A B i j) = remainder k A B i j i j := by
  have ht : TT k (remainder k A B i j) :=
    ((piTT_tt hk i j).sub (h.first.scale _)).sub (h.second.scale _)
  have ha : pair (remainder k A B i j) A = 0 := by
    rw [remainder,pair_comm,pair_sub,pair_sub,pair_mul,pair_mul,pair_comm A (piTT _ _ _),
      reproduce h.first,h.normA,h.perp]
    ring
  have hb : pair (remainder k A B i j) B = 0 := by
    rw [remainder,pair_comm,pair_sub,pair_sub,pair_mul,pair_mul,pair_comm B (piTT _ _ _),
      reproduce h.second,h.normB,pair_comm B A,h.perp]
    ring
  calc
    _ = pair (remainder k A B i j) (piTT k i j - (A i j / 2) • A - (B i j / 2) • B) := rfl
    _ = _ := by
      rw [pair_sub,pair_sub,pair_mul,pair_mul,ha,hb,pair_comm,reproduce ht]
      ring

private theorem remainder_zero (hk : k ≠ 0) (h : Ortho k A B) (i j : I) :
    remainder k A B i j = 0 := by
  have he : ∑ m, ∑ n, remainder k A B m n m n = 0 := by
    have ht : ∑ m, ∑ n, remainder k A B m n m n =
        (∑ m, ∑ n, piTT k m n m n) - pair A A / 2 - pair B B / 2 := by
      simp only [remainder,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,
        Finset.sum_sub_distrib,← Finset.sum_div,pair]
    rw [ht,piTT_trace hk,h.normA,h.normB]
    norm_num
  have hn (m n : I) : 0 ≤ remainder k A B m n m n := by
    rw [← remainder_norm hk h]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hi : ∑ n, remainder k A B i n i n = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => Finset.sum_nonneg (fun n _ => hn m n))).mp
      he i (Finset.mem_univ _)
  apply LatticeTT.zero_of_norm
  rw [remainder_norm hk h]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun n _ => hn i n)).mp hi j (Finset.mem_univ _)

theorem completeness (hk : k ≠ 0) (h : Ortho k A B) (i j m n : I) :
    (A i j * A m n + B i j * B m n)/2 = piTT k i j m n := by
  have he := congrFun (congrFun (remainder_zero hk h i j) m) n
  simp only [remainder,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  linear_combination -he

theorem polarized_sum (hk : k ≠ 0) {U : Fin 2 → Tensor ℝ}
    (ht : ∀ a, TT k (U a)) (hn : ∀ a b, pair (U a) (U b) = if a=b then 2 else 0)
    (i j m n : I) :
    (∑ d, U d i j * U d m n)/2 = piTT k i j m n := by
  rw [Fin.sum_univ_two]
  exact completeness hk ⟨ht 0,ht 1,by simp [hn],by simp [hn],by simp [hn]⟩ _ _ _ _

theorem lattice_sum {p : LatticeTT.Lattice} (hp : p ≠ 0) (i j m n : I) :
    (∑ d, LatticeTT.pol p d i j * LatticeTT.pol p d m n)/2 =
      piTT (fun a => (p a : ℝ)) i j m n := by
  have hk : (fun a => (p a : ℝ)) ≠ (0 : Vec ℝ) := by
    intro h
    apply hp
    funext i
    exact Int.cast_eq_zero.mp (congrFun h i)
  exact polarized_sum hk (U:=LatticeTT.pol p) (fun a => LatticeTT.pol_tt hp a)
    (LatticeTT.pol_pair hp) _ _ _ _

#print axioms reproduce
#print axioms completeness
#print axioms polarized_sum
#print axioms lattice_sum
end ADM.Slice.Tidal.Projector
