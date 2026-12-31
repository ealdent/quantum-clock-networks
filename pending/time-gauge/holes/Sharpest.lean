import Leaving

/- **How well the emission can show the time at best.** The number of quanta outside shows the time up to about `1 / √N`. This page shows that no other use of the emission does much better if the quanta leave independently. The limit comes from the chance in the emission. It is not the limit that the number of outcomes gives, and not the one that the energy gives. -/
namespace Sharpest
open scoped InnerProductSpace ComplexConjugate
open OneTime Emission Leaving ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **A hand that points at two different angles needs outcomes that differ.** `P` and `Q` are readings with the same outcomes, for instance of the same thing at two times. `f` is any rule that makes a direction from the outcome. Suppose that it should point at `z` in the first reading and at `w` in the second. Then the two errors together are at least the distance between `z` and `w`, times the overlap of the two distributions of the outcomes. -/
theorem two {ν : Type*} [Fintype ν] {P Q : ν → V →L[ℂ] V} (hP : Reading P) (hQ : Reading Q) {Φ : V} (one : ‖Φ‖ = 1) (f : ν → ℂ) (z w : ℂ) : ‖z - w‖ * ∑ n, ‖P n Φ‖ * ‖Q n Φ‖ ≤ ‖hand P f Φ - z • Φ‖ + ‖hand Q f Φ - w • Φ‖ := by
  have sP : √(∑ n, ‖P n Φ‖ ^ 2) = 1 := by rw [hP.total, one]; simp
  have sQ : √(∑ n, ‖Q n Φ‖ ^ 2) = 1 := by rw [hQ.total, one]; simp
  have eP : √(∑ n, (‖f n - z‖ * ‖P n Φ‖) ^ 2) = ‖hand P f Φ - z • Φ‖ := by
    simp only [mul_pow]
    rw [← hP.miss, Real.sqrt_sq (norm_nonneg _)]
  have eQ : √(∑ n, (‖f n - w‖ * ‖Q n Φ‖) ^ 2) = ‖hand Q f Φ - w • Φ‖ := by
    simp only [mul_pow]
    rw [← hQ.miss, Real.sqrt_sq (norm_nonneg _)]
  have a := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun n => ‖f n - z‖ * ‖P n Φ‖) fun n => ‖Q n Φ‖
  have b := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun n => ‖f n - w‖ * ‖Q n Φ‖) fun n => ‖P n Φ‖
  rw [eP, sQ, mul_one] at a
  rw [eQ, sP, mul_one] at b
  refine le_trans ?_ (add_le_add a b)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  have t : ‖z - w‖ ≤ ‖f n - z‖ + ‖f n - w‖ := by
    rw [norm_sub_rev (f n) z, show z - w = (z - f n) + (f n - w) by ring]
    exact norm_add_le _ _
  have p : 0 ≤ ‖P n Φ‖ * ‖Q n Φ‖ := by positivity
  nlinarith

theorem less_one {ι : Type*} (A : Finset ι) (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) : 1 - ∑ i ∈ A, a i ≤ ∏ i ∈ A, (1 - a i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have : ∏ j ∈ A, (1 - a j) ≤ 1 := Finset.prod_le_one (fun j _ => by linarith [h1 j]) fun j _ => by linarith [h0 j]
    nlinarith [h0 i, h1 i]

theorem root {ι : Type*} (A : Finset ι) (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i) : √(∏ i ∈ A, a i) = ∏ i ∈ A, √(a i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.sqrt_mul (h0 i), ih]

/-- One quantum: how much two chances overlap. -/
theorem single {p q : ℝ} (hp : 1 / 4 ≤ p ∧ p ≤ 3 / 4) (hq : 1 / 4 ≤ q ∧ q ≤ 3 / 4) : 1 - (p - q) ^ 2 ≤ √p * √q + √(1 - p) * √(1 - q) := by
  have key : ∀ {a b : ℝ}, 1 / 4 ≤ a → 1 / 4 ≤ b → (√a - √b) ^ 2 ≤ (a - b) ^ 2 := fun {a b} ha hb => by
    have h1 : 1 / 2 ≤ √a := Real.le_sqrt_of_sq_le (by linarith)
    have h2 : 1 / 2 ≤ √b := Real.le_sqrt_of_sq_le (by linarith)
    have e : a - b = (√a - √b) * (√a + √b) := by nlinarith [Real.sq_sqrt (show 0 ≤ a by linarith), Real.sq_sqrt (show 0 ≤ b by linarith)]
    rw [e, mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
  have a := key hp.1 hq.1
  have b := key (show 1 / 4 ≤ 1 - p by linarith) (show 1 / 4 ≤ 1 - q by linarith)
  nlinarith [Real.sq_sqrt (show 0 ≤ p by linarith), Real.sq_sqrt (show 0 ≤ q by linarith), Real.sq_sqrt (show 0 ≤ 1 - p by linarith), Real.sq_sqrt (show 0 ≤ 1 - q by linarith)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ℝ → (ι → Bool) → V →L[ℂ] V} {Φ : V} {T : ℝ} {p : ι → ℝ → ℝ}

/-- **The overlap of what is outside at two times.** If the quanta leave independently, and the chances at both times lie between `1 / 4` and `3 / 4`, then the overlap is at least one minus the sum of the squares of the differences of the chances. -/
theorem overlap (h : Independent Q Φ T p) {s t : ℝ} (s0 : 0 ≤ s) (sT : s < T) (t0 : 0 ≤ t) (tT : t < T) (hs : ∀ i, 1 / 4 ≤ p i s ∧ p i s ≤ 3 / 4) (ht : ∀ i, 1 / 4 ≤ p i t ∧ p i t ≤ 3 / 4) : 1 - ∑ i, (p i s - p i t) ^ 2 ≤ ∑ b, ‖Q s b Φ‖ * ‖Q t b Φ‖ := by
  have size : ∀ u, 0 ≤ u → u < T → (∀ i, 1 / 4 ≤ p i u ∧ p i u ≤ 3 / 4) → ∀ b, ‖Q u b Φ‖ = ∏ i, √(if b i then p i u else 1 - p i u) := fun u u0 uT hu b => by
    rw [← Real.sqrt_sq (norm_nonneg (Q u b Φ)), h.chances u u0 uT, weight, root]
    intro i
    split_ifs <;> linarith [(hu i).1, (hu i).2]
  have e : ∑ b, ‖Q s b Φ‖ * ‖Q t b Φ‖ = ∏ i, (√(p i s) * √(p i t) + √(1 - p i s) * √(1 - p i t)) := by
    rw [Finset.sum_congr rfl fun b _ => by rw [size s s0 sT hs, size t t0 tT ht, ← Finset.prod_mul_distrib], product fun i (c : Bool) => √(if c then p i s else 1 - p i s) * √(if c then p i t else 1 - p i t)]
    simp
  rw [e]
  refine (less_one Finset.univ (fun i => (p i s - p i t) ^ 2) (fun i => sq_nonneg _) fun i => ?_).trans (Finset.prod_le_prod (fun i _ => ?_) fun i _ => single (hs i) (ht i))
  · nlinarith [(hs i).1, (hs i).2, (ht i).1, (ht i).2]
  · nlinarith [(hs i).1, (hs i).2, (ht i).1, (ht i).2]

/-- **The best possible hand.** The quanta leave independently. `f` is any rule that makes a direction from the full pattern of what is outside, not only from the number. Then its errors at two times `s` and `t` add up to at least the distance between the two directions, times one minus the sum of the squares of the differences of the chances. -/
theorem best (h : Independent Q Φ T p) {s t : ℝ} (s0 : 0 ≤ s) (sT : s < T) (t0 : 0 ≤ t) (tT : t < T) (hs : ∀ i, 1 / 4 ≤ p i s ∧ p i s ≤ 3 / 4) (ht : ∀ i, 1 / 4 ≤ p i t ∧ p i t ≤ 3 / 4) (f : (ι → Bool) → ℂ) (z w : ℂ) :
    ‖z - w‖ * (1 - ∑ i, (p i s - p i t) ^ 2) ≤ ‖hand (Q s) f Φ - z • Φ‖ + ‖hand (Q t) f Φ - w • Φ‖ :=
  (mul_le_mul_of_nonneg_left (overlap h s0 sT t0 tT hs ht) (norm_nonneg _)).trans (two (h.reads s s0 sT) (h.reads t t0 tT) h.one f z w)

/-- **If the quanta are independent, no hand made from the emission is better than about `1 / √N`.** `N` quanta leave independently and evenly, so that the chance to be outside is `s / T` at the time `s` and `t / T` at the time `t`. Both times are in the middle half of the stretch, and `N ((t - s) / T)² = 1 / 3`. Then every hand made from what is outside has an error of at least `3 / (4 √N)` at one of the two times. -/
theorem limit [Nonempty ι] (h : Independent Q Φ T p) {s t : ℝ} (hT : 0 < T) (hs : T / 4 ≤ s ∧ s ≤ 3 * T / 4) (ht : T / 4 ≤ t ∧ t ≤ 3 * T / 4) (ps : ∀ i, p i s = s / T) (pt : ∀ i, p i t = t / T) (far : Fintype.card ι * (s / T - t / T) ^ 2 = 1 / 3) (f : (ι → Bool) → ℂ) :
    3 / (4 * √(Fintype.card ι)) ≤ max ‖hand (Q s) f Φ - turn (2 * Real.pi * (s / T)) • Φ‖ ‖hand (Q t) f Φ - turn (2 * Real.pi * (t / T)) • Φ‖ := by
  have N0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have q : ∀ {u : ℝ}, T / 4 ≤ u ∧ u ≤ 3 * T / 4 → 1 / 4 ≤ u / T ∧ u / T ≤ 3 / 4 := fun {u} hu => ⟨by rw [le_div_iff₀ hT]; linarith [hu.1], by rw [div_le_iff₀ hT]; linarith [hu.2]⟩
  have b := best h (s := s) (t := t) (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [ht.1]) (by linarith [ht.2]) (fun i => by rw [ps]; exact q hs) (fun i => by rw [pt]; exact q ht) f (turn (2 * Real.pi * (s / T))) (turn (2 * Real.pi * (t / T)))
  simp only [ps, pt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, far] at b
  have d : |s / T - t / T| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(q hs).1, (q ht).2], by linarith [(q hs).2, (q ht).1]⟩
  have c := chord d
  have r0 : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr N0
  have g : 9 / 16 ≤ √(Fintype.card ι : ℝ) * |s / T - t / T| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt N0.le, sq_abs, far]
    norm_num
  have : 3 / (4 * √(Fintype.card ι : ℝ)) ≤ 4 / 3 * |s / T - t / T| := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rcases le_total ‖hand (Q s) f Φ - turn (2 * Real.pi * (s / T)) • Φ‖ ‖hand (Q t) f Φ - turn (2 * Real.pi * (t / T)) • Φ‖ with m | m
  · rw [max_eq_right m]; linarith
  · rw [max_eq_left m]; linarith

/-- All conditions of `limit` can be met, for as many quanta as one likes: take `3 k²` quanta and `3 k` steps as in `Leaving`, and the times `T / 3` and `T / 3 + T / (3 k)`. -/
theorem met {k : ℕ} [NeZero (3 * k)] (hk : 0 < k) (hT : 0 < T) : let s := (k : ℕ) * T / (3 * k : ℕ); let t := (k + 1 : ℕ) * T / (3 * k : ℕ)
    Independent (Leaving.seen (ι := Fin (3 * k ^ 2)) (n := 3 * k) T) (Leaving.whole (Fin (3 * k ^ 2)) (3 * k)) T (fun _ => chance (3 * k) T) ∧ (T / 4 ≤ s ∧ s ≤ 3 * T / 4) ∧ (T / 4 ≤ t ∧ t ≤ 3 * T / 4) ∧ chance (3 * k) T s = s / T ∧ chance (3 * k) T t = t / T ∧ Fintype.card (Fin (3 * k ^ 2)) * (s / T - t / T) ^ 2 = 1 / 3 := by
  intro s t
  have k0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have es : s = T / 3 := by simp only [s]; push_cast; field_simp
  have et : t = T / 3 + T / (3 * k) := by simp only [t]; push_cast; field_simp
  have q : T / (3 * k) ≤ T / 3 := by gcongr; linarith
  have q0 : 0 < T / (3 * k) := by positivity
  refine ⟨independent T, ⟨by rw [es]; linarith, by rw [es]; linarith⟩, ⟨by rw [et]; linarith, by rw [et]; linarith⟩, chance_step hT (by omega), chance_step hT (by omega), ?_⟩
  rw [es, et, Fintype.card_fin]
  push_cast
  field_simp
  ring

/-- **How near two times can be.** A hand made from the emission is said to tell two times apart if its error at each is at most a quarter of the distance between the two directions. `N` quanta leave independently and evenly. Then two times in the middle half of the stretch that are told apart by any hand made from what is outside are at least `T / √(2 N)` apart. -/
theorem told (h : Independent Q Φ T p) {s t : ℝ} (hT : 0 < T) (hs : T / 4 ≤ s ∧ s ≤ 3 * T / 4) (ht : T / 4 ≤ t ∧ t ≤ 3 * T / 4) (ne : s ≠ t) (ps : ∀ i, p i s = s / T) (pt : ∀ i, p i t = t / T) (f : (ι → Bool) → ℂ)
    (es : ‖hand (Q s) f Φ - turn (2 * Real.pi * (s / T)) • Φ‖ ≤ ‖turn (2 * Real.pi * (s / T)) - turn (2 * Real.pi * (t / T))‖ / 4) (et : ‖hand (Q t) f Φ - turn (2 * Real.pi * (t / T)) • Φ‖ ≤ ‖turn (2 * Real.pi * (s / T)) - turn (2 * Real.pi * (t / T))‖ / 4) :
    T ^ 2 ≤ 2 * Fintype.card ι * (s - t) ^ 2 := by
  have q : ∀ {u : ℝ}, T / 4 ≤ u ∧ u ≤ 3 * T / 4 → 1 / 4 ≤ u / T ∧ u / T ≤ 3 / 4 := fun {u} hu => ⟨by rw [le_div_iff₀ hT]; linarith [hu.1], by rw [div_le_iff₀ hT]; linarith [hu.2]⟩
  have b := best h (s := s) (t := t) (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [ht.1]) (by linarith [ht.2]) (fun i => by rw [ps]; exact q hs) (fun i => by rw [pt]; exact q ht) f (turn (2 * Real.pi * (s / T))) (turn (2 * Real.pi * (t / T)))
  simp only [ps, pt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
  have d : |s / T - t / T| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(q hs).1, (q ht).2], by linarith [(q hs).2, (q ht).1]⟩
  have ne' : s / T - t / T ≠ 0 := by rw [← sub_div]; exact div_ne_zero (sub_ne_zero.mpr ne) hT.ne'
  have c := (mul_pos four_pos (abs_pos.mpr ne')).trans_le (chord d)
  have g : 1 / 2 ≤ Fintype.card ι * (s / T - t / T) ^ 2 := by
    by_contra k
    push_neg at k
    nlinarith
  rw [← sub_div, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at g
  linarith

omit [DecidableEq ι] in
/-- **And they need not be much farther apart.** Let the emission be as in `Steady`, and let the hand of the hole go round once in the stretch `T`. Two times are told apart in the same sense by the hand of the hole if their distance is at least `2π √v / r` and at most `T / 2`. For `N` independent quanta this is about `π T / √N`. -/
theorem apart {ν : Type*} [Fintype ν] {P : ℝ → ν → V →L[ℂ] V} {x : ν → ℝ} {m : ℝ → ℝ} {r v : ℝ} (h : Steady P x Φ T m r v) (hT : 0 < T) {s t : ℝ} (s0 : 0 ≤ s) (sT : s < T) (far : 2 * Real.pi * √v / r ≤ |s - t|) (half : |s - t| ≤ T / 2) :
    ‖dial (P s) x m T (2 * Real.pi / T) Φ - turn (2 * Real.pi * (s / T)) • Φ‖ ≤ ‖turn (2 * Real.pi * (s / T)) - turn (2 * Real.pi * (t / T))‖ / 4 := by
  have e : 2 * Real.pi * (s / T) = 2 * Real.pi / T * s := by ring
  have a := h.shows (2 * Real.pi / T) s0 sT
  rw [← e, abs_of_pos (by positivity)] at a
  have d : |s / T - t / T| = |s - t| / T := by rw [← sub_div, abs_div, abs_of_pos hT]
  have c := chord (a := s / T) (b := t / T) (by rw [d, div_le_iff₀ hT]; linarith)
  rw [d] at c
  have : 2 * Real.pi / T * √v / r ≤ |s - t| / T := by
    rw [le_div_iff₀ hT]
    refine le_trans (le_of_eq ?_) far
    field_simp
  linarith

/-- **The limit from the number of outcomes.** Without any condition on the emission: let a rule `g` guess from the outcome which of `K` times it is. Then the chances to be right, summed over the `K` times, are at most the number of outcomes. So with a chance of at least `q` at each time, `K q` is at most this number, which is `N + 1` for the number of `N` quanta. -/
theorem guess {ν : Type*} [Fintype ν] {K : ℕ} {P : Fin K → ν → V →L[ℂ] V} (hP : ∀ k, Reading (P k)) (one : ‖Φ‖ = 1) (g : ν → Fin K) {q : ℝ} (right : ∀ k, q ≤ ∑ n, if g n = k then ‖P k n Φ‖ ^ 2 else 0) : K * q ≤ Fintype.card ν := by
  have small : ∀ k n, ‖P k n Φ‖ ^ 2 ≤ 1 := fun k n => by
    have t := (hP k).total Φ
    rw [one, one_pow] at t
    exact (Finset.single_le_sum (f := fun n => ‖P k n Φ‖ ^ 2) (fun n _ => sq_nonneg _) (Finset.mem_univ n)).trans_eq t
  calc (K : ℝ) * q = ∑ _k : Fin K, q := by simp
    _ ≤ ∑ k, ∑ n, (if g n = k then ‖P k n Φ‖ ^ 2 else 0) := Finset.sum_le_sum fun k _ => right k
    _ = ∑ n, ‖P (g n) n Φ‖ ^ 2 := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ => by simp
    _ ≤ ∑ _n : ν, 1 := Finset.sum_le_sum fun n _ => small _ n
    _ = _ := by simp

#print axioms two
#print axioms less_one
#print axioms root
#print axioms single
#print axioms overlap
#print axioms best
#print axioms limit
#print axioms met
#print axioms told
#print axioms apart
#print axioms guess
end Sharpest
