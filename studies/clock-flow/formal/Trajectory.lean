import ClockFlow.Certificate

/-! Include the states at the physical positions, with their actual
probability weights. A fixed generator uses cumulative bare mass as time. -/
noncomputable section
namespace ClockFlow.Fine
open Finset
variable {P G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {H Z p : P → ℝ} {F : P → G →ₗ[ℂ] G} {u v : G}
    {X : P → G} {l m : List P} {r : ℝ}

theorem fixed_generator {T : G →ₗ[ℂ] G} (t : T.IsSymmetric) (Z : P → ℝ) (l : List P) (u : G) :
    run (fun i => evolve t (Z i)) l u = evolve t (l.map Z).sum u := by
  induction l generalizing u with
  | nil => exact (zero_time t _).symm
  | cons i l ih => rw [run,ih,group,List.map_cons,List.sum_cons,add_comm]

omit [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] in
theorem before {a b U : P → G → G} (g : ∀ i x, U i (a i x) = b i x) {i : P}
    (h : Wire a b X (l ++ i::m) u v) :
    a i (X i) = run U l u := by
  induction l generalizing u with
  | nil => exact h.1
  | cons j l ih =>
    rw [List.cons_append,Wire] at h
    rw [run,← h.1,g]
    exact ih h.2

omit [FiniteDimensional ℂ G] in
theorem unit_run (V : P → G ≃ₗᵢ[ℂ] G) (l : List P) (u : G) :
    ‖run (fun i => ⇑(V i)) l u‖ = ‖u‖ := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih => rw [run,ih,(V i).norm_map]

variable [Fintype P]

theorem raw_history (a : ∀ i, 0 < p i) (norm : ∑ i, p i = 1)
    (pr : 0 < r) (b : ∀ i, 0 < Z i) (e : ∀ i, Z i = r*p i)
    (s : (∑ i, demand (H i) (Z i)) ≤ Real.pi/2)
    (f : ∀ i, 2*Z i ≤ 1) (t : ∀ i, (F i).IsSymmetric) (c : ∀ i, small (F i))
    (nd : l.Nodup) (all : ∀ i, i ∈ l)
    (h : Wire (fun i => input (F i) (H i) (Z i))
      (fun i => output (F i) (H i) (Z i)) X l u v) :
    ∃ prefixes : P → List P, (∀ i, ∃ m, l = prefixes i ++ i::m) ∧
      (∑ i, p i * ‖X i - run (ideal t Z) (prefixes i) u‖^2) ≤
      2*(score p H Z + bound p H Z r ^ 2) * ‖u‖^2 := by
  choose V gate using fun i => (gate_realization (t i) (H i) (b i)).1
  choose prefixes rest step using fun i => List.append_of_mem (all i)
  refine ⟨prefixes,fun i => ⟨rest i,step i⟩,?_⟩
  have g := joint_guard b s
  have local_cost (i : P) : ‖X i - run (ideal t Z) (prefixes i) u‖^2 ≤
      2*(distance2 (H i) (Z i) + bound p H Z r ^ 2)*‖u‖^2 := by
    have d := nd
    have w := h
    rw [step i] at d w
    let y := run (fun j => ⇑(V j)) (prefixes i) u
    have know : input (F i) (H i) (Z i) (X i) = y :=
      before (U := fun j => ⇑(V j)) gate w
    have j := display (t i) (c i) (g i) (b i) know
    rw [show ‖y‖ = ‖u‖ from unit_run V _ _] at j
    have k := all_words a norm pr b e s f t c gate _ (List.nodup_append.mp d).1 u
    have q := norm_sub_le (X i - y) (run (ideal t Z) (prefixes i) u - y)
    rw [sub_sub_sub_cancel_right,norm_sub_rev (run (ideal t Z) (prefixes i) u) y] at q
    apply (pow_le_pow_left₀ (norm_nonneg _) (q.trans (add_le_add j k)) 2).trans
    rw [← error_sq]
    linarith [sq_nonneg (error (H i) (Z i)*‖u‖ - bound p H Z r*‖u‖)]
  apply (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (local_cost i) (a i).le)).trans
  have d (i : P) : p i * (2*(distance2 (H i) (Z i) + bound p H Z r ^ 2)*‖u‖^2) =
      2*(p i*distance2 (H i) (Z i) + p i*bound p H Z r ^ 2)*‖u‖^2 := by ring
  simp only [d,← sum_mul,← mul_sum,sum_add_distrib,norm,one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (certificate a b g).2.1 le_rfl) (by norm_num)) (sq_nonneg _)

end ClockFlow.Fine
