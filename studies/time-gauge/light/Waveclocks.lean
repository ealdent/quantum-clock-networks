import Matched
import Stored
import Mathlib.Data.Finsupp.Order

/- **A field is full of clocks.** So far the clocks were given. Here they come out of an ordinary quantum field in a box, for example light. A pattern says how many quanta there are in each wave. The law turns each pattern with its energy. The rest of the universe can be anything, with any law of its own, as long as it does not act on the waves that are used.

The hand of a wave takes one quantum out of it. More generally, take some quanta out of some waves and put others in. If this changes the energy, it is the hand of a clock (`swap`, `swap_ticks`). Two such exchanges that bring the same energy and have no wave in common are two clocks that run at one rate (`clocks`). Two waves of one frequency are the simplest example (`pair`). Two waves of nearly the same frequency make a slow hand (`beat`).

So every state of such a universe that never changes and has enough quanta in these waves is a mixture of histories that follow the law (`light`). -/
namespace Waveclocks
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Instants Within Unfolds Matched Stored ContinuousLinearMap MeasureTheory

section field
variable {κ : Type*}

instance : MeasurableSpace (κ →₀ ℕ) := ⊤
instance : DiscreteMeasurableSpace (κ →₀ ℕ) := ⟨fun _ => trivial⟩
instance [Countable κ] : Countable (κ →₀ ℕ) := (Finsupp.graph_injective κ ℕ).countable

/-- The energy of a pattern of quanta: each quantum of the wave `k` has the energy `ω k`. -/
noncomputable def energy (ω : κ → ℝ) (n : κ →₀ ℕ) : ℝ := n.sum fun k m => m * ω k

theorem energy_add (ω : κ → ℝ) (n m : κ →₀ ℕ) : energy ω (n + m) = energy ω n + energy ω m := by
  classical
  exact Finsupp.sum_add_index' (fun k => by simp) fun k a b => by push_cast; ring

theorem energy_one (ω : κ → ℝ) (k : κ) (m : ℕ) : energy ω (Finsupp.single k m) = m * ω k := Finsupp.sum_single_index (by simp)

/-- No wave belongs to both. -/
def Alien (p q : κ →₀ ℕ) : Prop := ∀ k, p k = 0 ∨ q k = 0

theorem Alien.symm {p q : κ →₀ ℕ} (h : Alien p q) : Alien q p := fun k => (h k).symm

theorem Alien.add {p q r : κ →₀ ℕ} (h : Alien p r) (h' : Alien q r) : Alien (p + q) r := fun k => by
  have := h k
  have := h' k
  rw [Finsupp.add_apply]
  omega

theorem Alien.many {p q : κ →₀ ℕ} (h : Alien p q) (m : ℕ) : Alien (m • p) q := fun k => by
  rcases h k with e | e
  · left; rw [Finsupp.smul_apply, e, smul_zero]
  · right; exact e

variable [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

variable (κ W) in
/-- **A universe with a field in it.** `κ` is the set of the waves, at most countably many. For each pattern of quanta there is one state of the rest `W`. The rest can be anything. -/
abbrev Field := Store (κ →₀ ℕ) W

/-- Takes the quanta `p` out of the field. If they are not all there, nothing is left. -/
noncomputable def take (p : κ →₀ ℕ) : Field κ W →L[ℂ] Field κ W := lower (· + p) (add_left_injective p)

omit [CompleteSpace W] in
theorem take_at (p : κ →₀ ℕ) (f : Field κ W) (n : κ →₀ ℕ) : take p f n = f (n + p) := lower_at _ f n

omit [CompleteSpace W] in
theorem take_add (p q : κ →₀ ℕ) : take (W := W) p * take q = take (p + q) := by
  refine ContinuousLinearMap.ext fun f => same fun n => ?_
  rw [ContinuousLinearMap.mul_apply, take_at, take_at, take_at, add_assoc]

omit [CompleteSpace W] in
theorem take_com (p q : κ →₀ ℕ) : Commute (take (W := W) p) (take q) := by
  show take p * take q = take q * take p
  rw [take_add, take_add, add_comm]

theorem put_com (p q : κ →₀ ℕ) : Commute (adjoint (take (W := W) p)) (adjoint (take (W := W) q)) := (take_com p q).star_star

/-- Taking quanta out of some waves and putting quanta into others do not disturb each other. -/
theorem put_take {p q : κ →₀ ℕ} (h : Alien p q) : Commute (adjoint (take (W := W) p)) (take (W := W) q) := by
  refine lower_free _ _ (fun n => by simp only [add_right_comm]) fun x y e => ⟨y - p, ?_⟩
  refine (tsub_add_cancel_of_le fun k => ?_).symm
  have e := DFunLike.congr_fun e k
  simp only [Finsupp.add_apply] at e
  rcases h k with z | z <;> omega

/-- **An exchange.** The quanta `q` are taken out of the field, and the quanta `p` are put into it. With `p = 0` and one quantum of the wave `k` for `q`, this is the hand of a single wave, known as the operator of Susskind and Glogower. -/
noncomputable def swap (p q : κ →₀ ℕ) : Field κ W →L[ℂ] Field κ W := adjoint (take (W := W) p) * take (W := W) q

theorem swap_star (p q : κ →₀ ℕ) : adjoint (swap (W := W) p q) = swap q p := by
  rw [swap, swap, ← star_eq_adjoint, star_mul, star_eq_adjoint, star_eq_adjoint, adjoint_adjoint]

theorem swap_norm (p q : κ →₀ ℕ) (f : Field κ W) : ‖swap p q f‖ ^ 2 = chance {n | q ≤ n} f := by
  rw [swap, ContinuousLinearMap.mul_apply, take, raise_norm, take, lower_norm]
  congr 1
  ext n
  exact ⟨fun ⟨m, hm⟩ => by rw [← hm]; exact (le_add_self : q ≤ m + q), fun h => ⟨n - q, tsub_add_cancel_of_le h⟩⟩

theorem swap_small (p q : κ →₀ ℕ) : ‖swap (W := W) p q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
  rw [swap, ContinuousLinearMap.mul_apply, take, raise_norm]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (lower_small _) (norm_nonneg _))

theorem swap_com {p q p' q' : κ →₀ ℕ} (h : Alien p q') (h' : Alien q p') : Commute (swap (W := W) p q) (swap p' q') :=
  ((put_com p p').mul_right (put_take h)).mul_left ((put_take h'.symm).symm.mul_right (take_com q q'))

theorem swap_mul {p q p' q' : κ →₀ ℕ} (h : Alien q p') : swap (W := W) p q * swap p' q' = swap (p + p') (q + q') := by
  have e := (put_take (W := W) h.symm).eq
  rw [swap, swap, swap, ← take_add q q', mul_assoc, ← mul_assoc (take q), ← e, mul_assoc, ← mul_assoc, ← star_eq_adjoint, ← star_eq_adjoint, ← star_mul, take_add, add_comm p', star_eq_adjoint]

theorem swap_pow {p q : κ →₀ ℕ} (h : Alien p q) (m : ℕ) : swap (W := W) p q ^ m = swap (m • p) (m • q) := by
  induction m with
  | zero =>
    have z : take (W := W) (0 : κ →₀ ℕ) = 1 := ContinuousLinearMap.ext fun f => same fun n => by rw [take_at, add_zero]; rfl
    rw [pow_zero, zero_smul, zero_smul, swap, z, ← star_eq_adjoint, star_one, one_mul]
  | succ m ih => rw [pow_succ, ih, swap_mul ((h.symm).many m), ← succ_nsmul, ← succ_nsmul]

/-- **The law.** A pattern of quanta turns with its energy, and the rest follows its own law `R`, whatever this is. -/
noncomputable def law (ω : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (t : ℝ) : Field κ W ≃ₗᵢ[ℂ] Field κ W := swing (fun n => turn (-energy ω n * t)) (fun _ => turn_norm _) (R t)

variable {ω : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

/-- **The law turns every exchange evenly**, with the energy that the exchange brings into the field. -/
theorem swap_ticks (p q : κ →₀ ℕ) (t : ℝ) (f : Field κ W) : swap p q (law ω R t f) = turn ((energy ω p - energy ω q) * t) • law ω R t (swap p q f) := by
  refine same fun n => ?_
  rw [at_smul, law, swing_at, swap, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  by_cases h : ∃ m, m + p = n
  · obtain ⟨m, rfl⟩ := h
    have r : ∀ g : Field κ W, adjoint (take p) g (m + p) = g m := fun g => raise_at _ g m
    rw [r, r, take_at, take_at, swing_at, smul_smul, ← turn_add]
    congr 2
    rw [energy_add, energy_add]
    ring
  · push_neg at h
    have r : ∀ g : Field κ W, adjoint (take p) g n = 0 := fun g => raise_none _ g h
    rw [r, r, map_zero, smul_zero, smul_zero]

/-- Four sets of waves that have no wave in common. -/
structure Apart (p q p' q' : κ →₀ ℕ) : Prop where
  pq : Alien p q
  pp : Alien p p'
  pq' : Alien p q'
  qp : Alien q p'
  qq : Alien q q'
  pq'' : Alien p' q'

/-- **A field is full of clocks.** Take any two exchanges of quanta that bring the same energy into the field, and that have no wave in common. They are the hands of two clocks: the law turns both at one rate, and they do not disturb each other. Nothing is asked of the rest of the universe and of its law. -/
theorem clocks (R : ℝ → W ≃ₗᵢ[ℂ] W) {p q p' q' : κ →₀ ℕ} (h : Apart p q p' q') (same : energy ω p - energy ω q = energy ω p' - energy ω q') (runs : energy ω p - energy ω q ≠ 0) : Two (law ω R) (swap p q) (swap p' q') (energy ω p - energy ω q) where
  short := swap_small p q
  small := swap_small p' q'
  apart := (swap_com h.pq' h.qp).eq
  free := by rw [swap_star]; exact (swap_com h.qq h.pp).eq
  first t f := swap_ticks p q t f
  second t f := by rw [same]; exact swap_ticks p' q' t f
  runs := runs

/-- The chance that the difference of the two clocks can be asked `m` times and something is found is the chance that there are enough quanta. -/
theorem enough {p q p' q' : κ →₀ ℕ} (h : Apart p q p' q') (m : ℕ) (f : Field κ W) : ‖(ahead (swap p q) (swap p' q') ^ m) f‖ ^ 2 = chance {n | m • (p + q') ≤ n} f := by
  have e : Alien (q + p') (p + q') := (h.pq.symm.add h.pp.symm).symm.add ((h.qq.add h.pq'').symm) |>.symm
  rw [ahead, swap_star, swap_mul h.pp, swap_pow e, swap_norm]

/-- One exchange, but with no quanta put in, takes one quantum out of a wave. -/
noncomputable def hand (k : κ) : Field κ W →L[ℂ] Field κ W := swap 0 (Finsupp.single k 1)

theorem hand_at (k : κ) (f : Field κ W) (n : κ →₀ ℕ) : hand k f n = f (n + Finsupp.single k 1) := by
  have z : take (W := W) (0 : κ →₀ ℕ) = 1 := ContinuousLinearMap.ext fun f => same fun n => by rw [take_at, add_zero]; rfl
  rw [hand, swap, z, ← star_eq_adjoint, star_one, one_mul, take_at]

/-- **Two waves of one frequency are two clocks.** Examples are the two polarisations of one wave of light, and two waves that run in different directions. -/
theorem pair (R : ℝ → W ≃ₗᵢ[ℂ] W) {j k : κ} (jk : j ≠ k) (same : ω j = ω k) (runs : ω j ≠ 0) : Two (law ω R) (hand j) (hand k) (-ω j) := by
  have z : ∀ r : κ →₀ ℕ, Alien 0 r := fun r i => Or.inl rfl
  have a : Alien (Finsupp.single j 1) (Finsupp.single k 1) := fun i => by
    by_cases e : j = i
    · right; subst e; exact Finsupp.single_eq_of_ne jk
    · left; exact Finsupp.single_eq_of_ne (Ne.symm e)
  have e0 : energy ω 0 = 0 := Finsupp.sum_zero_index
  have e1 : ∀ i, energy ω (Finsupp.single i 1) = ω i := fun i => by rw [energy_one]; push_cast; ring
  have := clocks (ω := ω) R (p := 0) (q := Finsupp.single j 1) (p' := 0) (q' := Finsupp.single k 1) ⟨z _, z _, z _, (z _).symm, a, z _⟩ (by rw [e1, e1, same]) (by rw [e0, e1, zero_sub]; exact neg_ne_zero.mpr runs)
  rwa [e0, e1, zero_sub] at this

/-- The beat of the waves `j` and `k`: one quantum goes from the wave `k` to the wave `j`. The law turns it with the difference of the two frequencies. So two waves of nearly the same frequency make a slow hand. -/
noncomputable def beat (j k : κ) : Field κ W →L[ℂ] Field κ W := swap (Finsupp.single j 1) (Finsupp.single k 1)

/-- **Every unchanging state of a field with enough quanta is a mixture of histories.** The universe is a field and any rest. Take two exchanges of quanta as in `clocks`, for instance one quantum out of each of two waves of one frequency (`pair`), or the beats of two pairs of waves. Let the state `Φ` never change. Except with a chance of at most `x ^ 4`, let there be enough quanta to make the difference of the two exchanges `L + K` times, with `L ≥ 5 K ^ 2 / x ^ 3`. Then `Φ` is a mixture of histories with `K` moments, up to `x`, in the sense of `Matched.Mixture`: they follow the law, and in each of them both hands show the same time. No clock is assumed. The hands are made from the field. -/
theorem light {T : ℝ} [Fact (0 < T)] (R : ℝ → W ≃ₗᵢ[ℂ] W) {p q p' q' : κ →₀ ℕ} (h : Apart p q p' q') (same : energy ω p - energy ω q = energy ω p' - energy ω q') (runs : energy ω p - energy ω q ≠ 0)
    {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ c : ℂ, law ω R t Φ = c • Φ) (round : ∃ m : ℤ, (energy ω p - energy ω q) * T = 2 * Real.pi * m) {K L : ℕ} (hK : K ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 4) (many : 5 * K ^ 2 / x ^ 3 ≤ L)
    (quanta : chance {n | ¬ (L + K) • (p + q') ≤ n} Φ ≤ x ^ 4) :
    Mixture (law ω R) (swap p q) (swap p' q') T (energy ω p - energy ω q) Φ K L x := by
  refine (clocks R h same runs).histories one rest round hK x0 x1 many ?_
  rw [enough h]
  have := chance_not {n | (L + K) • (p + q') ≤ n} Φ
  rw [one, one_pow, Set.compl_setOf] at this
  linarith

/-- A thing `B` in the rest of the universe. -/
noncomputable def beside (B : W →L[ℂ] W) : Field κ W →L[ℂ] Field κ W := B.compLpL 2 Measure.count

omit [Countable κ] [CompleteSpace W] in
theorem beside_at (B : W →L[ℂ] W) (f : Field κ W) (n : κ →₀ ℕ) : beside B f n = B (f n) := Measure.ae_count_iff.mp (B.coeFn_compLpL f) n

omit [CompleteSpace W] in
theorem beside_take (B : W →L[ℂ] W) (p : κ →₀ ℕ) : Commute (beside (κ := κ) B) (take p) :=
  ContinuousLinearMap.ext fun f => same fun n => by rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, beside_at, take_at, take_at, beside_at]

theorem beside_put (B : W →L[ℂ] W) (p : κ →₀ ℕ) : Commute (beside (κ := κ) B) (adjoint (take (W := W) p)) := by
  refine ContinuousLinearMap.ext fun f => same fun n => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, beside_at]
  by_cases h : ∃ m, m + p = n
  · obtain ⟨m, rfl⟩ := h
    have r : ∀ g : Field κ W, adjoint (take p) g (m + p) = g m := fun g => raise_at _ g m
    rw [r, r, beside_at]
  · push_neg at h
    have r : ∀ g : Field κ W, adjoint (take p) g n = 0 := fun g => raise_none _ g h
    rw [r, r, map_zero]

theorem beside_swap (B : W →L[ℂ] W) (p q : κ →₀ ℕ) : Commute (beside (κ := κ) B) (swap (W := W) p q) := by
  rw [swap]
  exact Commute.mul_right (beside_put B p) (beside_take B q)

/-- **So the result holds for everything in the rest of the universe.** -/
theorem beside_free (B : W →L[ℂ] W) (p q p' q' : κ →₀ ℕ) : Commute (beside (κ := κ) B) (swap (W := W) p' q') ∧ Commute (beside (κ := κ) B) (ahead (swap (W := W) p q) (swap p' q')) := by
  refine ⟨beside_swap B p' q', ?_⟩
  rw [ahead, swap_star]
  exact Commute.mul_right (beside_swap B q p) (beside_swap B p' q')

end field

#print axioms energy_add
#print axioms energy_one
#print axioms Alien.symm
#print axioms Alien.add
#print axioms Alien.many
#print axioms take_at
#print axioms take_add
#print axioms take_com
#print axioms put_com
#print axioms put_take
#print axioms swap_star
#print axioms swap_norm
#print axioms swap_small
#print axioms swap_com
#print axioms swap_mul
#print axioms swap_pow
#print axioms swap_ticks
#print axioms clocks
#print axioms enough
#print axioms hand_at
#print axioms pair
#print axioms light
#print axioms beside_at
#print axioms beside_take
#print axioms beside_put
#print axioms beside_swap
#print axioms beside_free
end Waveclocks
