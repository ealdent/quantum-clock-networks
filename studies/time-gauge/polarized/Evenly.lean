import Circular

/- **A row of turning waves.** The waves stand at the points `a`, `a + 2`, `a + 4`, … For such a row the four operators that take a wave away have an exact action. One gives zero, two multiply the row by a number, and the last one gives a number times one fixed state, the same for all points at which it acts. -/
namespace Evenly
open Swaps Mirror Weave Entries Reorder Relations Strike Circular Glide

/-- The points of the row. -/
def spot (a : Right) (N : ℕ) : Right := ⟨a.1 + 2 * N, by
  have : (a.1 + 2 * (N : ℂ)).re = a.1.re + 2 * N := by simp
  rw [this]
  have := a.2
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith⟩

/-- The number by which the operator for `u` and `ū` multiplies the row. -/
noncomputable def gain (a : Right) (y : ℂ) : ℕ → ℂ
  | 0 => 1
  | N + 1 => (y + (spot a N).1) / (y + (spot a N).1 - 1) * gain a y N

/-- The number by which the operator for `ū` and `u` multiplies the row. -/
noncomputable def loss (a : Right) (y : ℂ) : ℕ → ℂ
  | 0 => 1
  | N + 1 => (y + (spot a N).1) / (y + (spot a N).1 + 1) * loss a y N

/-- The number for the operator with `ū` twice. -/
noncomputable def turn (a : Right) (y : ℂ) (N : ℕ) : ℂ := 2 * N * gain a y N / (y + (spot a N).1 - 1)

/-- None of the factors has a pole or a zero in the denominator. -/
def Away (a : Right) (y : ℂ) (N : ℕ) : Prop := ∀ j < N, y + (spot a j).1 - 1 ≠ 0 ∧ y + (spot a j).1 + 1 ≠ 0

theorem spot_next (a : Right) (N : ℕ) : (spot a (N + 1)).1 = (spot a N).1 + 2 := by simp only [spot]; push_cast; ring

theorem loss_gain (a : Right) (y : ℂ) (N : ℕ) (h : Away a y N) : loss a y N * (y + (spot a N).1 - 1) = gain a y N * (y + (spot a N).1 - 2 * N - 1) := by
  induction N with
  | zero => simp [loss, gain]
  | succ N ih =>
    have i := ih fun j hj => h j (by omega)
    obtain ⟨h1, h2⟩ := h N (by omega)
    rw [loss, gain, spot_next]
    set s := y + (spot a N).1 with hs
    rw [show y + ((spot a N).1 + 2) = s + 2 by rw [hs]; ring]
    have : s / (s - 1) * gain a y N * (s + 2 - 2 * ((N + 1 : ℕ) : ℂ) - 1) = s / (s - 1) * (loss a y N * (s - 1)) := by
      rw [i]; push_cast; ring
    rw [this]
    field_simp
    ring

section chain
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The row, made with any operators. -/
noncomputable def row (up : ℕ → Bool → Bool → M →ₗ[ℂ] M) (o : M) : ℕ → M
  | 0 => o
  | N + 1 => uu (on (up N) (row up o N))

/-- The state that is left by the last operator. -/
noncomputable def rest (up : ℕ → Bool → Bool → M →ₗ[ℂ] M) (o : M) : ℕ → M
  | 0 => 0
  | N + 1 => ub (on (up N) (row up o N))

/-- The two ways to add a mixed wave to the row are linked. -/
def Link (up : ℕ → Bool → Bool → M →ₗ[ℂ] M) (o : M) (N : ℕ) : Prop :=
  bu (on (up N) (row up o N)) = (2 * (N : ℂ) + 1) • ub (on (up N) (row up o N)) - (2 * (N : ℂ)) • uu (on (up N) (rest up o N))

/-- The empty state is known. -/
theorem start {lo : Bool → Bool → M →ₗ[ℂ] M} {o : M} (h : ∀ a b, lo a b o = if a = b then o else 0) : Known lo o 0 1 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [uu, ub, bu, bb, on, h, if_true, if_false, reduceCtorEq] <;> module

/-- **The action on the row**, if the links are there. -/
theorem chain {lo : Bool → Bool → M →ₗ[ℂ] M} {up : ℕ → Bool → Bool → M →ₗ[ℂ] M} {o : M} {a : Right} {y : ℂ} (h0 : ∀ a b, lo a b o = if a = b then o else 0)
    (rule : ∀ j, Rule lo (up j) (y + (spot a j).1)) (N : ℕ) (aw : Away a y N) (link : ∀ j < N, Link up o j) : Known lo (row up o N) (rest up o N) (gain a y N) (loss a y N) (turn a y N) := by
  induction N with
  | zero => simpa [row, rest, gain, loss, turn] using start h0
  | succ N ih =>
    have aw' : Away a y N := fun j hj => aw j (by omega)
    obtain ⟨n1, n2⟩ := aw N (by omega)
    have K := ih aw' fun j hj => link j (by omega)
    have := K.next (rule N) n1 n2 (n := 2 * (N : ℂ)) (link N (by omega)) (by rw [turn]; field_simp) (loss_gain a y N aw')
    have e : turn a y (N + 1) = (2 * (N : ℂ) + 2) * ((y + (spot a N).1) / (y + (spot a N).1 - 1) * gain a y N) / (y + (spot a N).1 + 1) := by
      rw [turn, spot_next, gain, show y + ((spot a N).1 + 2) - 1 = y + (spot a N).1 + 1 by ring]
      push_cast
      ring
    rw [e]
    exact this

end chain

section links
variable (a : Right)

/-- The points at which questions are asked: all points to the right of `1/2`, and the mirror images of the points of the row. -/
def seen : Set ℂ := {y | 1 / 2 < y.re} ∪ {y | ∃ m : ℕ, y = -(spot a m).1}

theorem seen_apart {y : ℂ} (h : y ∈ seen a) (N : ℕ) : (y + (spot a N).1) ^ 2 - 1 ≠ 0 := by
  rcases h with h | ⟨m, rfl⟩
  · exact square_ne ⟨y, h⟩ (spot a N)
  · intro e
    have e' : (((2 * ((N : ℤ) - m)) ^ 2 - 1 : ℤ) : ℂ) = 0 := by
      rw [← e]
      simp only [spot]
      push_cast
      ring
    have e'' : (2 * ((N : ℤ) - m)) ^ 2 - 1 = 0 := by exact_mod_cast e'
    have : (2 : ℤ) ∣ 1 := ⟨2 * ((N : ℤ) - m) ^ 2, by linear_combination -e''⟩
    omega

theorem seen_away {y : ℂ} (h : y ∈ seen a) (N : ℕ) : Away a y N := fun j _ => by
  have := seen_apart a h j
  rw [show (y + (spot a j).1) ^ 2 - 1 = (y + (spot a j).1 - 1) * (y + (spot a j).1 + 1) by ring] at this
  exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩

/-- The states, up to what these questions cannot see. -/
abbrev Seen := Acts ⧸ mute (seen a)

/-- A wave is made. -/
noncomputable def makeS (N : ℕ) (c d : Bool) : Seen a →ₗ[ℂ] Seen a := (mute (seen a)).mapQ (mute (seen a)) (put ((spot a N, c), d)) fun _ h => put_mute h _ _ _

/-- A wave is taken away. -/
noncomputable def takeS {y : ℂ} (hy : y ∈ seen a) (c d : Bool) : Seen a →ₗ[ℂ] Seen a := (mute (seen a)).mapQ (mute (seen a)) (wipe c d y) fun _ h => wipe_mute h _ _ hy

theorem ruleS {y : ℂ} (hy : y ∈ seen a) (N : ℕ) : Rule (takeS a hy) (makeS a N) (y + (spot a N).1) := fun a' b c d q => by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  have := congrArg (mute (seen a)).mkQ (wipe_put a' b c d y (spot a N) x)
  simp only [map_smul, map_add] at this
  rw [show takeS a hy a' b (makeS a N c d ((mute (seen a)).mkQ x)) = (mute (seen a)).mkQ (wipe a' b y (put ((spot a N, c), d) x)) from rfl, this]
  split_ifs
  · simp only [Fintype.sum_bool, map_add, map_smul]
    rfl
  · simp only [map_zero]
    rfl

theorem emptyS {y : ℂ} (hy : y ∈ seen a) (c d : Bool) : takeS a hy c d ((mute (seen a)).mkQ bare) = if c = d then (mute (seen a)).mkQ bare else 0 := by
  rw [show takeS a hy c d ((mute (seen a)).mkQ bare) = (mute (seen a)).mkQ (wipe c d y bare) from rfl, wipe_bare]
  split_ifs
  · rfl
  · exact map_zero _

theorem mirror (N : ℕ) : -(spot a N).1 ∈ seen a := Or.inr ⟨N, rfl⟩

/-- **The metric at a mirrored point is symmetric**, in the new directions. -/
theorem even (N : ℕ) (q : Seen a) : uu (on (makeS a N) (bb (on (takeS a (mirror a N)) q))) + ub (on (makeS a N) (bu (on (takeS a (mirror a N)) q)))
    = bu (on (makeS a N) (ub (on (takeS a (mirror a N)) q))) + bb (on (makeS a N) (uu (on (takeS a (mirror a N)) q))) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  have h := (Submodule.Quotient.mk_eq_zero _).mpr (odd_mute (G := seen a) (Y := spot a N) (fun z hz => seen_apart a hz N) x)
  have h' : makeS a N true true (takeS a (mirror a N) false true ((mute (seen a)).mkQ x)) + makeS a N true false (takeS a (mirror a N) false false ((mute (seen a)).mkQ x))
      - (makeS a N false true (takeS a (mirror a N) true true ((mute (seen a)).mkQ x)) + makeS a N false false (takeS a (mirror a N) true false ((mute (seen a)).mkQ x))) = 0 := by
    rw [← h, odd_apply, strike_apply, strike_apply]
    rfl
  rw [← sub_eq_zero]
  have k := congrArg (Complex.I • ·) h'
  simp only [smul_zero] at k
  rw [← k]
  simp only [uu, ub, bu, bb, on, map_add, map_sub, map_smul]
  match_scalars <;> ring

theorem gain_mirror (N : ℕ) : gain a (-(spot a N).1) N ≠ 0 := by
  have : ∀ j ≤ N, gain a (-(spot a N).1) j ≠ 0 := fun j => by
    induction j with
    | zero => intro _; exact one_ne_zero
    | succ j ih =>
      intro hj
      refine mul_ne_zero (div_ne_zero ?_ (seen_away a (mirror a N) (j + 1) j (by omega)).1) (ih (by omega))
      have e : -(spot a N).1 + (spot a j).1 = ((2 * ((j : ℤ) - N) : ℤ) : ℂ) := by simp only [spot]; push_cast; ring
      rw [e]
      exact_mod_cast (by omega : (2 * ((j : ℤ) - N)) ≠ 0)
  exact this N le_rfl

/-- **The links are there**, as far as these questions can see. -/
theorem linkS (N : ℕ) : Link (makeS a) ((mute (seen a)).mkQ bare) N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have K := chain (emptyS a (mirror a N)) (ruleS a (mirror a N)) N (seen_away a (mirror a N) N) ih
    have e := even a N (row (makeS a) ((mute (seen a)).mkQ bare) N)
    rw [K.none, K.more, K.less, K.turn, bb_zero, add_zero, uu_smul, ub_smul, bu_smul] at e
    have l := loss_gain a (-(spot a N).1) N (seen_away a (mirror a N) N)
    have t : turn a (-(spot a N).1) N = -(2 * N * gain a (-(spot a N).1) N) := by rw [turn, neg_add_cancel, zero_sub, div_neg, div_one]
    have l' : loss a (-(spot a N).1) N = (2 * N + 1) * gain a (-(spot a N).1) N := by linear_combination -l
    rw [t, l'] at e
    have g := gain_mirror a N
    refine smul_right_injective _ g ?_
    show gain a (-(spot a N).1) N • _ = gain a (-(spot a N).1) N • _
    rw [← e]
    module

end links

/-- The row of turning waves. -/
noncomputable def turning (a : Right) (N : ℕ) : Waves := row (fun j c d => create c d (spot a j)) empty N

/-- The row in which the last wave is of the mixed kind. -/
noncomputable def mixed (a : Right) (N : ℕ) : Waves := rest (fun j c d => create c d (spot a j)) empty N

theorem known_on (a : Right) (N : ℕ) : ∃ x v : Acts, row (makeS a) ((mute (seen a)).mkQ bare) N = (mute (seen a)).mkQ x ∧ rest (makeS a) ((mute (seen a)).mkQ bare) N = (mute (seen a)).mkQ v ∧ turning a N = state x ∧ mixed a N = state v := by
  induction N with
  | zero => exact ⟨bare, 0, rfl, rfl, rfl, rfl⟩
  | succ N ih =>
    obtain ⟨x, v, h1, -, h3, -⟩ := ih
    refine ⟨uu fun c d => put ((spot a N, c), d) x, ub fun c d => put ((spot a N, c), d) x, ?_, ?_, ?_, ?_⟩
    · rw [row, h1]; rfl
    · rw [rest, h1]; rfl
    · rw [turning, row, ← turning, h3]; rfl
    · rw [mixed, rest, ← turning, h3]; rfl

/-- **The links are there** in the Hilbert space. -/
theorem link (a : Right) (N : ℕ) : Link (fun j c d => create c d (spot a j)) empty N := by
  obtain ⟨x, v, h1, h2, h3, h4⟩ := known_on a N
  have h := linkS a N
  rw [Link, h1, h2, ← sub_eq_zero] at h
  have m : bu (fun c d => put ((spot a N, c), d) x) - ((2 * (N : ℂ) + 1) • ub (fun c d => put ((spot a N, c), d) x) - (2 * (N : ℂ)) • uu fun c d => put ((spot a N, c), d) v) ∈ mute (seen a) :=
    (Submodule.Quotient.mk_eq_zero _).mp h
  have z : state _ = 0 := (Submodule.Quotient.mk_eq_zero voids).mpr fun t => by rw [meet_comm]; exact mute_meet (G := seen a) (fun z => Or.inl z.2) t m
  rw [Link, ← sub_eq_zero, ← turning, ← mixed, h3, h4]
  exact z

theorem right_away (a y : Right) (N : ℕ) : Away a y.1 N := seen_away a (Or.inl y.2) N

/-- **The exact action on a row of turning waves**, for every number of waves and every point at which a wave is taken away. -/
theorem turning_known (a y : Right) (N : ℕ) : Known (fun c d => remove c d y) (turning a N) (mixed a N) (gain a y.1 N) (loss a y.1 N) (turn a y.1 N) :=
  chain (fun c d => lower_vac c d y) (fun j c d e f q => exchange c d e f y (spot a j) q) N (right_away a y N) fun j _ => link a j

#print axioms spot_next
#print axioms loss_gain
#print axioms start
#print axioms chain
#print axioms seen_apart
#print axioms seen_away
#print axioms ruleS
#print axioms emptyS
#print axioms mirror
#print axioms even
#print axioms gain_mirror
#print axioms linkS
#print axioms known_on
#print axioms link
#print axioms right_away
#print axioms turning_known
end Evenly
