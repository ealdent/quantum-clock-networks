import Quiet

/- Any number of waves, each in its own bell curve. Their energies, without the
   means, add up like independent errors do: the squares add. -/
namespace Crowd
open Complex Quiet

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Waves that do not disturb each other. Only the first n of them are asked for. -/
structure Waves (h p : ℕ → Module.End ℂ F) (n : ℕ) : Prop where
  one : ∀ j < n, Wave (h j) (p j)
  hh : ∀ i < n, ∀ j < n, Commute (h i) (h j)
  pp : ∀ i < n, ∀ j < n, Commute (p i) (p j)
  hp : ∀ i < n, ∀ j < n, i ≠ j → Commute (h i) (p j)

variable {h p : ℕ → Module.End ℂ F} {n : ℕ} {α : ℝ} {β : ℕ → ℝ} {z : ℕ → ℂ}

theorem Waves.less (w : Waves h p n) {m : ℕ} (l : m ≤ n) : Waves h p m :=
  ⟨fun j hj => w.one j (hj.trans_le l), fun i hi j hj => w.hh i (hi.trans_le l) j (hj.trans_le l),
    fun i hi j hj => w.pp i (hi.trans_le l) j (hj.trans_le l), fun i hi j hj => w.hp i (hi.trans_le l) j (hj.trans_le l)⟩

/-- The energy of wave j without its mean, and that of the first m waves. -/
noncomputable def piece (h p : ℕ → Module.End ℂ F) (α : ℝ) (β : ℕ → ℝ) (z : ℕ → ℂ) (j : ℕ) : Module.End ℂ F := act (h j) (p j) α (β j) (z j)
noncomputable def all (h p : ℕ → Module.End ℂ F) (α : ℝ) (β : ℕ → ℝ) (z : ℕ → ℂ) (m : ℕ) : Module.End ℂ F := ∑ j ∈ Finset.range m, piece h p α β z j

theorem all_succ (m : ℕ) : all h p α β z (m + 1) = all h p α β z m + piece h p α β z m := Finset.sum_range_succ _ _

/-- The energy of one wave commutes with the other waves. -/
theorem piece_apart (w : Waves h p n) {i j : ℕ} (hi : i < n) (hj : j < n) (ij : i ≠ j) :
    Commute (piece h p α β z i) (h j) ∧ Commute (piece h p α β z i) (p j) := by
  have a := w.hh i hi j hj
  have b := w.pp i hi j hj
  have c := w.hp i hi j hj ij
  have d := (w.hp j hj i hi ij.symm).symm
  unfold piece act
  exact ⟨((((d.pow_left 2).smul_left _).add_left ((a.pow_left 2).smul_left _)).sub_left ((Commute.one_left _).smul_left _)),
    ((((b.pow_left 2).smul_left _).add_left ((c.pow_left 2).smul_left _)).sub_left ((Commute.one_left _).smul_left _))⟩

theorem all_apart (w : Waves h p n) {m j : ℕ} (hm : m ≤ j) (hj : j < n) :
    Commute (all h p α β z m) (h j) ∧ Commute (all h p α β z m) (p j) :=
  ⟨Commute.sum_left _ _ _ fun i hi => (piece_apart w ((Finset.mem_range.mp hi).trans_le (hm.trans hj.le)) hj (by have := Finset.mem_range.mp hi; omega)).1,
    Commute.sum_left _ _ _ fun i hi => (piece_apart w ((Finset.mem_range.mp hi).trans_le (hm.trans hj.le)) hj (by have := Finset.mem_range.mp hi; omega)).2⟩

/-- The squares of the single energies, added up. -/
noncomputable def own (h p : ℕ → Module.End ℂ F) (α : ℝ) (β : ℕ → ℝ) (z : ℕ → ℂ) (m : ℕ) : Module.End ℂ F := ∑ j ∈ Finset.range m, piece h p α β z j * piece h p α β z j

theorem own_apart (w : Waves h p n) {m j : ℕ} (hm : m ≤ j) (hj : j < n) :
    Commute (own h p α β z m) (h j) ∧ Commute (own h p α β z m) (p j) :=
  ⟨Commute.sum_left _ _ _ fun i hi => by
      have := (piece_apart (α := α) (β := β) (z := z) w ((Finset.mem_range.mp hi).trans_le (hm.trans hj.le)) hj (by have := Finset.mem_range.mp hi; omega)).1
      exact this.mul_left this,
    Commute.sum_left _ _ _ fun i hi => by
      have := (piece_apart (α := α) (β := β) (z := z) w ((Finset.mem_range.mp hi).trans_le (hm.trans hj.le)) hj (by have := Finset.mem_range.mp hi; omega)).2
      exact this.mul_left this⟩

/-- The shares of the waves, added up, and their squares. -/
noncomputable def sums (α : ℝ) (β : ℕ → ℝ) (z : ℕ → ℂ) (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, share α (β j) (z j)
noncomputable def squares (α : ℝ) (β : ℕ → ℝ) (z : ℕ → ℂ) (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, share α (β j) (z j) ^ 2

theorem squares_nonneg (m : ℕ) : 0 ≤ squares α β z m := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For two states at a right angle the squares add. -/
theorem add_sq {x y : F} (o : inner ℂ x y = 0) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have := @norm_add_sq ℂ _ _ _ _ x y
  rw [this, o]; simp

variable (α0 : 0 ≤ α) (β0 : ∀ j < n, 0 ≤ β j) (z0 : ∀ j < n, 0 < (z j).re) {u : F} (hu : ∀ j < n, Bell (h j) (p j) (z j) u)

include α0 β0 z0 hu

/-- **The energies of many waves add up like independent errors.** -/
theorem spread (w : Waves h p n) (m : ℕ) (hm : m ≤ n) : ‖all h p α β z m u‖ ^ 2 ≤ 2 * squares α β z m * ‖u‖ ^ 2 := by
  induction m with
  | zero => simp [all, squares]
  | succ m ih =>
    have mn : m < n := hm
    have wm := w.one m mn
    obtain ⟨c1, c2⟩ := all_apart (α := α) (β := β) (z := z) w le_rfl mn
    have b : Bell (h m) (p m) (z m) (all h p α β z m u) := (hu m mn).keep c1 c2
    have o : inner ℂ (all h p α β z m u) (piece h p α β z m u) = 0 := by
      rw [piece, act_is wm (z0 m mn) (hu m mn), inner_smul_right, off_mean wm (z0 m mn) b (hu m mn), mul_zero]
    have a := act_norm wm α0 (β0 m mn) (z0 m mn) (hu m mn)
    have a2 : ‖piece h p α β z m u‖ ^ 2 ≤ 2 * share α (β m) (z m) ^ 2 * ‖u‖ ^ 2 := by
      calc _ ≤ (Real.sqrt 2 * share α (β m) (z m) * ‖u‖) ^ 2 := by gcongr; exact a
        _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [all_succ, LinearMap.add_apply, add_sq o, squares, Finset.sum_range_succ, ← squares]
    linarith [ih mn.le]

/-- The products of the energies of different waves. -/
theorem mixed (w : Waves h p n) (m : ℕ) (hm : m ≤ n) :
    ‖(all h p α β z m * all h p α β z m - own h p α β z m) u‖ ≤ 4 * squares α β z m * ‖u‖ := by
  have key : ‖(all h p α β z m * all h p α β z m - own h p α β z m) u‖ ^ 2 ≤ (4 * squares α β z m * ‖u‖) ^ 2 := by
    induction m with
    | zero => simp [all, own, squares]
    | succ m ih =>
      have mn : m < n := hm
      have wm := w.one m mn
      obtain ⟨c1, c2⟩ := all_apart (α := α) (β := β) (z := z) w le_rfl mn
      obtain ⟨d1, d2⟩ := own_apart (α := α) (β := β) (z := z) w le_rfl mn
      set M := all h p α β z m with hM
      set O := own h p α β z m with hO
      set a := piece h p α β z m with ha
      have bM : Bell (h m) (p m) (z m) (M u) := (hu m mn).keep c1 c2
      have bO : Bell (h m) (p m) (z m) ((M * M - O) u) := (hu m mn).keep ((c1.mul_left c1).sub_left d1) ((c2.mul_left c2).sub_left d2)
      -- the new terms are twice the product of the new wave and the old ones
      have cM : M * a = a * M := by
        have e : a = ((α : ℝ) : ℂ) • p m ^ 2 + ((β m : ℝ) : ℂ) • h m ^ 2 - ((share α (β m) (z m) : ℝ) : ℂ) • 1 := rfl
        have : Commute M a := by
          rw [e]
          exact ((c2.pow_right 2).smul_right _).add_right ((c1.pow_right 2).smul_right _) |>.sub_right ((Commute.one_right _).smul_right _)
        exact this.eq
      have split : (all h p α β z (m + 1) * all h p α β z (m + 1) - own h p α β z (m + 1)) u = (M * M - O) u + (2 : ℂ) • a (M u) := by
        have : all h p α β z (m + 1) * all h p α β z (m + 1) - own h p α β z (m + 1) = (M * M - O) + (2 : ℂ) • (a * M) := by
          rw [all_succ, own, Finset.sum_range_succ, ← own, ← hM, ← hO, ← ha, two_smul, add_mul, mul_add, mul_add, cM]; abel
        rw [this]; rfl
      have ab : a (M u) = lam α (β m) (z m) • off (h m) (z m) (M u) := act_is wm (z0 m mn) bM
      have o : inner ℂ ((M * M - O) u) ((2 : ℂ) • a (M u)) = 0 := by
        rw [ab, inner_smul_right, inner_smul_right, off_mean wm (z0 m mn) bO bM, mul_zero, mul_zero]
      have n1 := act_norm wm α0 (β0 m mn) (z0 m mn) bM
      have n2 := spread α0 β0 z0 hu w m mn.le
      rw [← hM] at n2
      have s0 := squares_nonneg (α := α) (β := β) (z := z) m
      set E := share α (β m) (z m) with hE
      set T := squares α β z m with hT
      have n3 : ‖(2 : ℂ) • a (M u)‖ ^ 2 ≤ 16 * E ^ 2 * T * ‖u‖ ^ 2 := by
        rw [norm_smul, mul_pow]
        calc ‖(2 : ℂ)‖ ^ 2 * ‖a (M u)‖ ^ 2 ≤ 4 * (Real.sqrt 2 * E * ‖M u‖) ^ 2 := by
              rw [show ‖(2 : ℂ)‖ = 2 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num]; gcongr; exact n1
          _ = 8 * E ^ 2 * ‖M u‖ ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
          _ ≤ 8 * E ^ 2 * (2 * T * ‖u‖ ^ 2) := by gcongr
          _ = _ := by ring
      rw [split, add_sq o, show squares α β z (m + 1) = T + E ^ 2 from Finset.sum_range_succ _ _]
      have i := ih mn.le
      have : (4 * (T + E ^ 2) * ‖u‖) ^ 2 = (4 * T * ‖u‖) ^ 2 + 32 * E ^ 2 * T * ‖u‖ ^ 2 + 16 * E ^ 4 * ‖u‖ ^ 2 := by ring
      rw [this]
      have p1 : 0 ≤ E ^ 2 * T * ‖u‖ ^ 2 := by positivity
      have p2 : 0 ≤ E ^ 4 * ‖u‖ ^ 2 := by positivity
      linarith
  have s0 := squares_nonneg (α := α) (β := β) (z := z) m
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp key

/-- **The square of the energy of many waves** is bounded by the sum of the
    squares of their shares, and not by the square of the sum. -/
theorem twice (w : Waves h p n) (m : ℕ) (hm : m ≤ n) : ‖all h p α β z m (all h p α β z m u)‖ ≤ 34 * squares α β z m * ‖u‖ := by
  have a := mixed α0 β0 z0 hu w m hm
  have b : ‖own h p α β z m u‖ ≤ 30 * squares α β z m * ‖u‖ := by
    rw [own, LinearMap.sum_apply, squares, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have jn := (Finset.mem_range.mp hj).trans_le hm
    exact act_act_norm (w.one j jn) α0 (β0 j jn) (z0 j jn) (hu j jn)
  have e : all h p α β z m (all h p α β z m u) = (all h p α β z m * all h p α β z m - own h p α β z m) u + own h p α β z m u := by
    rw [LinearMap.sub_apply, sub_add_cancel]; rfl
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

#print axioms spread
#print axioms mixed
#print axioms twice
end Crowd
