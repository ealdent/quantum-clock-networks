import ClockFlow.Reach
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! A first nonzero endpoint moment detects a full linearly independent
sequence. Work over the real coefficient space of the spectral weights. -/
noncomputable section
namespace ClockFlow.Distance
open InnerProductSpace Finset Module Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : End ℝ E} {l r : E} {d : ℕ}

def power (T : End ℝ E) (l : E) (i : Fin (d+1)) := (T^i.val) l
def dual (T : End ℝ E) (r : E) (i : Fin (d+1)) := (T^(d-i.val)) r

structure Far (d : ℕ) (T : End ℝ E) (l r : E) : Prop where
  symm : T.IsSymmetric
  early : ∀ k : ℕ, k < d → inner ℝ ((T^k) l) r = 0
  late : inner ℝ ((T^d) l) r ≠ 0

theorem Far.pair (h : Far d T l r) (i j : Fin (d+1)) :
    inner ℝ (power T l i) (dual T r j) = inner ℝ ((T^(d-j.val+i.val)) l) r := by
  rw [pow_add,End.mul_apply,h.symm.pow]
  rfl

theorem Far.triangle (h : Far d T l r) {i j : Fin (d+1)} (e : i < j) :
    inner ℝ (power T l i) (dual T r j) = 0 := by
  rw [h.pair]
  exact h.early _ (by omega)

theorem Far.diagonal (h : Far d T l r) (i : Fin (d+1)) :
    inner ℝ (power T l i) (dual T r i) ≠ 0 := by
  rw [h.pair, Nat.sub_add_cancel (by omega : i.val ≤ d)]
  exact h.late

theorem Far.independent (h : Far d T l r) :
    LinearIndependent ℝ (power (d := d) T l) := by
  rw [Fintype.linearIndependent_iff]
  intro c z k
  by_contra n
  let s := univ.filter (fun j => c j ≠ 0)
  have ne : s.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,n⟩⟩
  let i := s.max' ne
  have ci : c i ≠ 0 := (mem_filter.mp (s.max'_mem ne)).2
  have e := congrArg (fun u => inner ℝ u (dual T r i)) z
  simp only [sum_inner,real_inner_smul_left,inner_zero_left] at e
  rw [sum_eq_single i] at e
  · exact (mul_ne_zero ci (h.diagonal i)) e
  · intro j _ bad
    by_cases off : c j = 0
    · rw [off,zero_mul]
    have p : j ≤ i := le_max' s j (mem_filter.mpr ⟨mem_univ _,off⟩)
    rw [h.triangle (p.lt_of_ne bad),mul_zero]
  simp

def stage (T : End ℝ E) (l : E) (i : Fin (d+1)) := gramSchmidtNormed ℝ (power T l) i

theorem Far.onb (h : Far d T l r) : Orthonormal ℝ (stage (d := d) T l) :=
  gramSchmidtNormed_orthonormal h.independent

theorem stage_in (T : End ℝ E) (l : E) (i : Fin (d+1)) :
    stage T l i ∈ span ℝ (power T l '' Set.Iic i) :=
  smul_mem _ _ (gramSchmidt_mem_span ℝ _ le_rfl)

theorem stage_left (T : End ℝ E) (l : E) {i j : Fin (d+1)} (p : i < j) :
    inner ℝ (stage T l j) (power T l i) = 0 := by
  rw [stage,gramSchmidtNormed,real_inner_smul_left,gramSchmidt_inv_triangular ℝ _ p,mul_zero]

theorem Far.reverse_zero (h : Far d T l r) {i j : Fin (d+1)} (p : i < j) :
    inner ℝ (stage T l i) (dual T r j) = 0 := by
  have s := stage_in T l i
  generalize stage T l i = y at s ⊢
  induction s using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k,hk,rfl⟩ := hz
    exact h.triangle (lt_of_le_of_lt hk p)
  | zero => simp
  | add x y _ _ a b => rw [inner_add_left,a,b,add_zero]
  | smul c x _ a => rw [real_inner_smul_left,a,mul_zero]

theorem Far.reverse_diagonal (h : Far d T l r) (i : Fin (d+1)) :
    inner ℝ (stage T l i) (dual T r i) ≠ 0 := by
  intro e
  have ne := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i h.independent)
  rw [stage,gramSchmidtNormed,real_inner_smul_left] at e
  have z := (mul_eq_zero.mp e).resolve_left (inv_ne_zero (by simpa using ne))
  apply h.diagonal i
  rw [gramSchmidt_def'' ℝ (power T l) i,inner_add_left,z,zero_add,sum_inner]
  apply sum_eq_zero
  intro j hj
  have k := h.reverse_zero (mem_Iio.mp hj)
  rw [stage,gramSchmidtNormed,real_inner_smul_left] at k
  have n := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j h.independent)
  rw [real_inner_smul_left,(mul_eq_zero.mp k).resolve_left (inv_ne_zero (by simpa using n)),mul_zero]

end ClockFlow.Distance
