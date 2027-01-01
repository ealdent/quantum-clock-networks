import ClockFlow.Seen

/-! The dimension certificate works in every finite-dimensional
subspace containing the tested vectors. The responding vectors can
lie anywhere, with no assumption on the ambient dimension. -/
noncomputable section
namespace ClockFlow.NoisyRank
open Finset Real Module Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {T : End ℝ E} {r : ℝ} {a : ℕ → E} {n : ℕ}

variable (K : Submodule ℝ E) [FiniteDimensional ℝ K]

def axis (i : Fin (finrank ℝ K)) : E := stdOrthonormalBasis ℝ K i

def capacity (T : End ℝ E) :=
  ∑ i, inner ℝ (axis K i) (T (axis K i))

theorem total : capacity K 1 = (finrank ℝ K:ℝ) := by
  have g (i : Fin (finrank ℝ K)) : ‖axis K i‖ = 1 :=
    (stdOrthonormalBasis ℝ K).orthonormal.norm_eq_one i
  simp [capacity,real_inner_self_eq_norm_sq,g]

theorem spent (T : End ℝ E) (x : E) (h : T x ∈ K) (r : ℝ) :
    capacity K (take r T x) = capacity K T - ‖T x‖^2 / cost r T x := by
  have d : ∑ i, inner ℝ (axis K i) (T x) * inner ℝ (axis K i) (T x) = ‖T x‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    refine Eq.trans ?_ ((stdOrthonormalBasis ℝ K).sum_inner_mul_inner
      (⟨T x,h⟩ : K) (⟨T x,h⟩ : K))
    apply sum_congr rfl
    intro i _
    change _ = inner ℝ (T x) (axis K i)*inner ℝ (axis K i) (T x)
    rw [real_inner_comm (T x)]
  unfold capacity
  simp only [take_apply,inner_sub_right,real_inner_smul_right,div_mul_eq_mul_div,
    sum_sub_distrib,← sum_div,d]

structure Readable (a b : ℕ → E) (n : ℕ) (q ε : ℝ) : Prop where
  source : ∀ j < n, a j ∈ K
  first : ∀ j < n, ‖a j‖ ≤ 1
  second : ∀ j < n, ‖b j‖ ≤ 1
  enough : ∀ j < n, q*(q+2*ε) ≤ (inner ℝ (a j) (b j))^2
  quiet : ∀ j < n, ∑ i ∈ range j, (inner ℝ (a i) (b j))^2 ≤ ε^2

variable {K} {b : ℕ → E} {q ε : ℝ}

omit [FiniteDimensional ℝ K] in
theorem Readable.shorten (h : Readable K a b (n+1) q ε) : Readable K a b n q ε :=
  ⟨fun j p => h.source j (by omega),fun j p => h.first j (by omega),
    fun j p => h.second j (by omega),fun j p => h.enough j (by omega),fun j p => h.quiet j (by omega)⟩

theorem Readable.sum (h : Readable K a b n q ε) (u : 0 ≤ q) (p : 0 < ε) :
    ∃ T : End ℝ E, Covers (ε*(ε+q)) a n T ∧ (∀ x ∈ K, T x ∈ K) ∧
      capacity K T + n*q^2 ≤ (finrank ℝ K : ℝ) := by
  induction n with
  | zero =>
    refine ⟨1,initial (by positivity) _,fun _ v => v,?_⟩
    rw [total,Nat.cast_zero,zero_mul,add_zero]
  | succ n ih =>
    obtain ⟨T,g,k,w⟩ := ih h.shorten
    have f := k _ (h.source n (by omega))
    have v := g.drop (h.first n (by omega)) (h.second n (by omega)) u p.le rfl
      (h.enough n (by omega)) (h.quiet n (by omega))
    refine ⟨_,g.step,fun x i => ?_,?_⟩
    · rw [take_apply]
      exact K.sub_mem (k _ i) (K.smul_mem _ f)
    rw [spent _ _ _ f,Nat.cast_succ]
    linarith

theorem Readable.bound (h : Readable K a b n q ε) (u : 0 ≤ q) (p : 0 < ε) :
    n*q^2 ≤ (finrank ℝ K:ℝ) := by
  obtain ⟨T,g,_,w⟩ := h.sum u p
  have v : 0 ≤ capacity K T := sum_nonneg fun _ _ => g.positive _
  linarith

end ClockFlow.NoisyRank
