import Table
import Mathlib.RingTheory.Derivation.Basic

/- Commutators that depend on the reading. Clocks read ten numbers, or as
   many as there are constraints. Each constraint shifts the readings. The
   idle ones keep their commutators. The commutator of two constraints that
   interact may be a different constraint at each reading. -/
namespace Bend
open Finset Table

variable {K B ι : Type*} [Field K] [CommRing B] [Algebra K B] [Fintype ι] [DecidableEq ι]

/-- The commutator of two shifts of the readings. -/
def com (D E : Derivation K B B) : Derivation K B B :=
  Derivation.mk' (D.toLinearMap ∘ₗ E.toLinearMap - E.toLinearMap ∘ₗ D.toLinearMap) fun a b => by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
      Derivation.leibniz, map_add, smul_eq_mul]
    ring

theorem com_apply (D E : Derivation K B B) (a : B) : com D E a = D (E a) - E (D a) := rfl

/-- A mixture of idle constraints. The amounts w depend on the reading. -/
def mix (l : ι → ι → Derivation K B B) (w : ι → ι → B) : Derivation K B B :=
  (2⁻¹ : K) • ∑ k, ∑ m, w k m • l k m

/-- What the clocks do. B is the ring of functions of the readings. The
    interacting constraints p and the idle ones l shift the readings. The
    commutators with idle constraints are those of the symmetric pattern.
    Nothing is assumed about the commutator of two interacting ones, except
    that it is a constraint again. -/
structure Readings (η : ι → K) (p : ι → Derivation K B B) (l : ι → ι → Derivation K B B) : Prop where
  unit : ∀ i, η i * η i = 1
  anti : ∀ i j, l i j = - l j i
  turn : ∀ i j k, com (l i j) (p k) = d η j k • p i - d η i k • p j
  table : ∀ i j k m, com (l i j) (l k m) = d η j k • l i m - d η i k • l j m - d η j m • l i k + d η i m • l j k
  /-- different constraints shift the readings differently -/
  free : ∀ (f : ι → B) (w : ι → ι → B), (∀ k m, w k m = - w m k) → ∑ k, f k • p k + mix l w = 0 →
    (∀ k, f k = 0) ∧ ∀ k m, w k m = 0
  /-- commutators are constraints -/
  shut : ∀ i j, ∃ (t : ι → B) (w : ι → ι → B), com (p i) (p j) = ∑ k, t k • p k + mix l w

variable {η : ι → K} {p : ι → Derivation K B B} {l : ι → ι → Derivation K B B}

/-- A sign as a function of the readings. -/
def sg (B : Type*) [CommRing B] [Algebra K B] (η : ι → K) (i : ι) : B := algebraMap K B (η i)

omit [DecidableEq ι] in
theorem mix_apply (w : ι → ι → B) (a : B) :
    mix l w a = algebraMap K B 2⁻¹ * ∑ k, ∑ m, w k m * l k m a := by
  have : ∀ (s : Finset ι) (f : ι → Derivation K B B), (∑ k ∈ s, f k) a = ∑ k ∈ s, f k a := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih => rw [sum_cons, sum_cons, Derivation.add_apply, ih]
  rw [mix, Derivation.smul_apply, Algebra.smul_def, this]
  congr 1
  exact sum_congr rfl fun k _ => by rw [this]; rfl

omit [DecidableEq ι] in
theorem sum_apply' (f : ι → B) (q : ι → Derivation K B B) (a : B) : (∑ k, f k • q k) a = ∑ k, f k * q k a := by
  have : ∀ (s : Finset ι) (f : ι → Derivation K B B), (∑ k ∈ s, f k) a = ∑ k ∈ s, f k a := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih => rw [sum_cons, sum_cons, Derivation.add_apply, ih]
  rw [this]; rfl

omit [DecidableEq ι] in
theorem less (f g : ι → B) : ∑ k, (f k - g k) • p k = ∑ k, f k • p k - ∑ k, g k • p k := by
  refine Derivation.ext fun a => ?_
  rw [Derivation.sub_apply, sum_apply', sum_apply', sum_apply', ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => sub_mul _ _ _

omit [DecidableEq ι] in
theorem mix_add (v w : ι → ι → B) : mix l (v + w) = mix l v + mix l w := by
  unfold mix
  rw [← smul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun m _ => by rw [Pi.add_apply, Pi.add_apply, add_smul]

omit [DecidableEq ι] in
theorem mix_neg (w : ι → ι → B) : mix l (-w) = - mix l w := by
  have := mix_add (l := l) w (-w)
  rw [add_neg_cancel] at this
  have z : mix l (0 : ι → ι → B) = 0 := by simp [mix]
  rw [z] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

variable [CharZero K]

theorem two : algebraMap K B 2⁻¹ * 2 = 1 := by
  rw [← map_ofNat (algebraMap K B) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]

/-- Only the antisymmetric part of the amounts matters. -/
theorem Readings.half (R : Readings η p l) (w : ι → ι → B) :
    mix l (fun k m => algebraMap K B 2⁻¹ * (w k m - w m k)) = mix l w := by
  refine Derivation.ext fun a => ?_
  have s : ∑ k, ∑ m, w m k * l k m a = - ∑ k, ∑ m, w k m * l k m a := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun m _ => by rw [R.anti m k, Derivation.neg_apply]; ring
  have two := two (K := K) (B := B)
  rw [mix_apply, mix_apply]
  congr 1
  have : ∀ k m, algebraMap K B 2⁻¹ * (w k m - w m k) * l k m a =
      algebraMap K B 2⁻¹ * (w k m * l k m a) - algebraMap K B 2⁻¹ * (w m k * l k m a) := fun k m => by ring
  simp only [this, sum_sub_distrib, ← mul_sum, s]
  linear_combination (∑ k, ∑ m, w k m * l k m a) * two

omit [CharZero K] in
theorem Readings.sg_sq (R : Readings η p l) (i : ι) : sg B η i * sg B η i = 1 := by
  rw [sg, ← map_mul, R.unit, map_one]

omit [CharZero K] in
theorem com_smul (w : B) (D E : Derivation K B B) : com (w • D) E = w • com D E - E w • D := by
  refine Derivation.ext fun a => ?_
  simp only [com_apply, Derivation.smul_apply, Derivation.sub_apply, smul_eq_mul, Derivation.leibniz]
  ring

/-- The commutator of a mixture of idle constraints with an interacting one. -/
theorem Readings.mix_turn (R : Readings η p l) {w : ι → ι → B} (hw : ∀ k m, w k m = - w m k) (j : ι) :
    com (mix l w) (p j) = ∑ k, (sg B η j * w k j) • p k - mix l fun k m => p j (w k m) := by
  refine Derivation.ext fun a => ?_
  have t : ∀ k m, l k m (p j a) = p j (l k m a) + (algebraMap K B (d η m j) * p k a - algebraMap K B (d η k j) * p m a) :=
    fun k m => by
      have := Derivation.congr_fun (R.turn k m j) a
      simp only [com_apply, Derivation.sub_apply, Derivation.smul_apply, Algebra.smul_def] at this
      linear_combination this
  have dd : ∀ m, algebraMap K B (d η m j) = if m = j then sg B η j else 0 := fun m => by
    unfold d δ sg
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero, map_zero]
  have two := two (K := K) (B := B)
  rw [com_apply, mix_apply, mix_apply, Derivation.sub_apply, sum_apply', mix_apply]
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul, map_sum]
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, t, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  have s1 : ∑ k, ∑ m, w k m * (algebraMap K B (d η m j) * p k a) = ∑ k, sg B η j * w k j * p k a :=
    sum_congr rfl fun k _ => by
      rw [sum_eq_single j (fun m _ h => by rw [dd, if_neg h]; ring) (by simp), dd, if_pos rfl]; ring
  have s2 : ∑ k, ∑ m, w k m * (algebraMap K B (d η k j) * p m a) = - ∑ k, sg B η j * w k j * p k a := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single j (fun m _ h => by rw [dd, if_neg h]; ring) (by simp), dd, if_pos rfl, hw j k]; ring
  have s3 : ∑ k, ∑ m, l k m a * p j (w k m) = ∑ k, ∑ m, p j (w k m) * l k m a :=
    sum_congr rfl fun k _ => sum_congr rfl fun m _ => mul_comm _ _
  rw [s1, s2, s3]
  linear_combination (∑ k, sg B η j * w k j * p k a) * two


omit [CharZero K] in
theorem com_swap (D E : Derivation K B B) : com D E = - com E D := by
  refine Derivation.ext fun a => ?_
  simp only [com_apply, Derivation.neg_apply]; ring
omit [CharZero K] in
theorem com_add (D D' E : Derivation K B B) : com (D + D') E = com D E + com D' E := by
  refine Derivation.ext fun a => ?_
  simp only [com_apply, Derivation.add_apply, map_add]; ring
omit [CharZero K] in
theorem com_sub (D D' E : Derivation K B B) : com (D - D') E = com D E - com D' E := by
  refine Derivation.ext fun a => ?_
  simp only [com_apply, Derivation.sub_apply, map_sub]; ring
omit [CharZero K] in
theorem com_num (c : K) (D E : Derivation K B B) : com (c • D) E = c • com D E := by
  refine Derivation.ext fun a => ?_
  simp only [com_apply, Derivation.smul_apply, Derivation.map_smul, smul_sub]
omit [CharZero K] in
theorem com_jacobi (D E F : Derivation K B B) : com D (com E F) = com (com D E) F + com E (com D F) := by
  refine Derivation.ext fun a => ?_
  simp only [com_apply, Derivation.add_apply, map_sub]; ring

/-! ## Idle constraints with amounts that depend on the reading -/

/-- All mixtures of idle constraints. -/
def idle (l : ι → ι → Derivation K B B) : Submodule B (Derivation K B B) :=
  Submodule.span B (Set.range fun q : ι × ι => l q.1 q.2)

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem idle_num {D : Derivation K B B} (h : D ∈ idle l) (c : K) : c • D ∈ idle l := by
  have : c • D = algebraMap K B c • D := Derivation.ext fun a => by
    rw [Derivation.smul_apply, Derivation.smul_apply, Algebra.smul_def, smul_eq_mul]
  rw [this]; exact (idle l).smul_mem _ h

omit [DecidableEq ι] [CharZero K] in
theorem mix_idle (w : ι → ι → B) : mix l w ∈ idle l :=
  idle_num (Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun m _ =>
    (idle l).smul_mem _ (Submodule.subset_span ⟨(k, m), rfl⟩)) _

theorem Readings.idle_mix (R : Readings η p l) {D : Derivation K B B} (h : D ∈ idle l) :
    ∃ w : ι → ι → B, (∀ k m, w k m = - w m k) ∧ D = mix l w := by
  suffices ∃ w : ι → ι → B, D = mix l w by
    obtain ⟨w, hw⟩ := this
    exact ⟨_, fun k m => by ring, hw.trans (R.half w).symm⟩
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨q, rfl⟩ := h
    refine ⟨fun k m => if k = q.1 ∧ m = q.2 then 2 else 0, Derivation.ext fun a => ?_⟩
    rw [mix_apply, sum_eq_single q.1 (fun k _ h => sum_eq_zero fun m _ => by rw [if_neg (fun e => h e.1), zero_mul])
      (by simp), sum_eq_single q.2 (fun m _ h => by rw [if_neg (fun e => h e.2), zero_mul]) (by simp),
      if_pos ⟨rfl, rfl⟩]
    linear_combination (- l q.1 q.2 a) * two (K := K) (B := B)
  | zero => exact ⟨0, by simp [mix]⟩
  | add _ _ _ _ h1 h2 =>
    obtain ⟨v, rfl⟩ := h1
    obtain ⟨w, rfl⟩ := h2
    exact ⟨v + w, (mix_add v w).symm⟩
  | smul c _ _ h =>
    obtain ⟨w, rfl⟩ := h
    refine ⟨fun k m => c * w k m, Derivation.ext fun a => ?_⟩
    rw [Derivation.smul_apply, mix_apply, mix_apply]
    simp only [mul_assoc, ← mul_sum, smul_eq_mul]
    ring

omit [CharZero K] in
/-- The commutator of two mixtures is a mixture. -/
theorem Readings.idle_com (R : Readings η p l) {D E : Derivation K B B} (hD : D ∈ idle l) (hE : E ∈ idle l) :
    com D E ∈ idle l := by
  have one : ∀ i j, ∀ E ∈ idle l, com (l i j) E ∈ idle l := fun i j E hE => by
    induction hE using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨q, rfl⟩ := h
      have g : ∀ k m, l k m ∈ idle l := fun k m => Submodule.subset_span ⟨(k, m), rfl⟩
      show com (l i j) (l q.1 q.2) ∈ idle l
      rw [R.table]
      exact (idle l).add_mem ((idle l).sub_mem ((idle l).sub_mem (idle_num (g _ _) _) (idle_num (g _ _) _))
        (idle_num (g _ _) _)) (idle_num (g _ _) _)
    | zero => rw [com_swap, show com 0 (l i j) = 0 from Derivation.ext fun a => by simp [com_apply], neg_zero]
              exact (idle l).zero_mem
    | add _ _ _ _ h1 h2 =>
      rw [com_swap, com_add, neg_add, ← com_swap, ← com_swap]; exact (idle l).add_mem h1 h2
    | smul c E hE h =>
      rw [com_swap, com_smul, neg_sub]
      rw [com_swap] at h
      exact (idle l).sub_mem ((idle l).smul_mem _ hE) ((idle l).smul_mem _ (neg_mem_iff.mp h))
  induction hD using Submodule.span_induction with
  | mem _ h => obtain ⟨q, rfl⟩ := h; exact one _ _ _ hE
  | zero => rw [show com 0 E = 0 from Derivation.ext fun a => by simp [com_apply]]; exact (idle l).zero_mem
  | add _ _ _ _ h1 h2 => rw [com_add]; exact (idle l).add_mem h1 h2
  | smul c D hD h => rw [com_smul]; exact (idle l).sub_mem ((idle l).smul_mem _ h) ((idle l).smul_mem _ hD)

/-- Interacting constraints do not make up an idle one. -/
theorem Readings.apart (R : Readings η p l) {f : ι → B} (h : ∑ k, f k • p k ∈ idle l) (k : ι) : f k = 0 := by
  obtain ⟨w, hw, e⟩ := R.idle_mix h
  refine (R.free f (-w) (fun k m => by simp only [Pi.neg_apply]; rw [hw k m]) ?_).1 k
  rw [mix_neg, e, add_neg_cancel]

omit [Fintype ι] [DecidableEq ι] in
theorem twice {x : B} (K : Type*) [Field K] [CharZero K] [Algebra K B] (h : 2 * x = 0) : x = 0 := by
  linear_combination (-x) * two (K := K) (B := B) + algebraMap K B 2⁻¹ * h

/-- Amounts that make no difference to the commutators are zero. -/
theorem Readings.none (R : Readings η p l) {v : ι → ι → ι → B} (hv : ∀ i k m, v i k m = - v i m k)
    (h : ∀ i j k, sg B η j * v i k j = sg B η i * v j k i) (i k m : ι) : v i k m = 0 := by
  let u : ι → ι → ι → B := fun i k m => sg B η k * sg B η m * v i k m
  have u1 : ∀ i k m, u i k m = - u i m k := fun i k m => by simp only [u]; rw [hv i k m]; ring
  have u2 : ∀ i k j, u i k j = u j k i := fun i k j => by
    simp only [u]; linear_combination sg B η k * h i j k
  have u0 : u i k m = 0 := twice K (by
    have a := u2 i k m; have b := u1 m k i; have c := u2 m i k; have e := u1 k i m; have f := u2 k m i
    have g := u1 i m k
    linear_combination a + b - c - e + f + g)
  linear_combination (sg B η k * sg B η m) * u0 - (sg B η m * sg B η m * v i k m) * R.sg_sq k - v i k m * R.sg_sq m


/-- The interacting constraints with some idle ones added. The amounts v
    depend on the reading. -/
def other (p : ι → Derivation K B B) (l : ι → ι → Derivation K B B) (v : ι → ι → ι → B) (i : ι) : Derivation K B B :=
  p i + mix l (v i)

/-- The part of a commutator that is not idle. -/
theorem Readings.mix_part (R : Readings η p l) {w : ι → ι → B} (hw : ∀ k m, w k m = - w m k) (j : ι) :
    com (mix l w) (p j) - ∑ k, (sg B η j * w k j) • p k ∈ idle l := by
  rw [R.mix_turn hw, sub_sub_cancel_left]
  exact (idle l).neg_mem (mix_idle _)

theorem Readings.com_other (R : Readings η p l) {v : ι → ι → ι → B} (hv : ∀ i k m, v i k m = - v i m k) (i j : ι) :
    com (other p l v i) (other p l v j) -
      (com (p i) (p j) + ∑ k, (sg B η j * v i k j - sg B η i * v j k i) • p k) ∈ idle l := by
  have e : com (other p l v i) (other p l v j) = com (p i) (p j) + com (mix l (v i)) (p j) - com (mix l (v j)) (p i) +
      com (mix l (v i)) (mix l (v j)) := by
    unfold other
    rw [com_add, com_swap (p i), com_add, com_swap (mix l (v i)) (p j + _), com_add, com_swap (p j) (p i),
      com_swap (p j) (mix l (v i)), com_swap (mix l (v j)) (mix l (v i))]
    abel
  rw [e]
  have h := (idle l).add_mem ((idle l).sub_mem (R.mix_part (hv i) j) (R.mix_part (hv j) i))
    (R.idle_com (mix_idle (v i)) (mix_idle (v j)))
  have s : ∑ k, (sg B η j * v i k j - sg B η i * v j k i) • p k =
      ∑ k, (sg B η j * v i k j) • p k - ∑ k, (sg B η i * v j k i) • p k := by
    exact less _ _
  rw [s]
  convert h using 1
  abel

/-- **The interacting constraints can be chosen in exactly one way so that
    their commutators are idle at every reading.** Nothing is lost: the
    chosen ones and the idle ones obey the same rules as before. -/
theorem Readings.settle (R : Readings η p l) :
    (∃ v : ι → ι → ι → B, (∀ i k m, v i k m = - v i m k) ∧ Readings η (other p l v) l ∧
      ∀ i j, com (other p l v i) (other p l v j) ∈ idle l) ∧
    ∀ v v' : ι → ι → ι → B, (∀ i k m, v i k m = - v i m k) → (∀ i k m, v' i k m = - v' i m k) →
      (∀ i j, com (other p l v i) (other p l v j) ∈ idle l) →
      (∀ i j, com (other p l v' i) (other p l v' j) ∈ idle l) → v = v' := by
  choose t w hw using R.shut
  -- a choice is good exactly if it removes t
  have good : ∀ v : ι → ι → ι → B, (∀ i k m, v i k m = - v i m k) →
      ((∀ i j, com (other p l v i) (other p l v j) ∈ idle l) ↔
        ∀ i j k, t i j k + (sg B η j * v i k j - sg B η i * v j k i) = 0) := fun v hv => by
    have h : ∀ i j, com (other p l v i) (other p l v j) -
        ∑ k, (t i j k + (sg B η j * v i k j - sg B η i * v j k i)) • p k ∈ idle l := fun i j => by
      have := (idle l).add_mem (R.com_other hv i j) (mix_idle (w i j))
      rw [hw] at this
      convert this using 1
      simp only [add_smul, sum_add_distrib]; abel
    refine ⟨fun g i j k => R.apart (f := fun k => t i j k + (sg B η j * v i k j - sg B η i * v j k i)) ?_ k,
      fun g i j => ?_⟩
    · have := (idle l).sub_mem (g i j) (h i j)
      rwa [sub_sub_cancel] at this
    · have := h i j
      simpa [g] using this
  constructor
  swap
  · intro v v' hv hv' g g'
    funext i k m
    have := R.none (v := fun i k m => v i k m - v' i k m) (fun i k m => by
      show v i k m - v' i k m = -(v i m k - v' i m k)
      rw [hv i k m, hv' i k m]; ring) (fun i j k => by
      linear_combination (good v hv).mp g i j k - (good v' hv').mp g' i j k) i k m
    exact sub_eq_zero.mp this
  have ts : ∀ i j k, t i j k = - t j i k := fun i j k => by
    have := R.apart (f := fun k => t i j k + t j i k) (by
      have e : ∑ k, (t i j k + t j i k) • p k = - mix l (w i j) - mix l (w j i) := by
        have := com_swap (p i) (p j)
        rw [hw, hw] at this
        simp only [add_smul, sum_add_distrib]
        rw [← eq_sub_iff_add_eq] at this
        rw [this]; abel
      rw [e]; exact (idle l).sub_mem ((idle l).neg_mem (mix_idle _)) (mix_idle _)) k
    exact eq_neg_of_add_eq_zero_left this
  let c : B := algebraMap K B 2⁻¹
  have cc : c * 2 = 1 := two
  let v : ι → ι → ι → B := fun i k m =>
    c * (sg B η k * t i k m - sg B η m * t i m k - sg B η k * sg B η m * sg B η i * t k m i)
  have hv : ∀ i k m, v i k m = - v i m k := fun i k m => by
    simp only [v]; rw [ts m k i]; ring
  have solve : ∀ i j k, t i j k + (sg B η j * v i k j - sg B η i * v j k i) = 0 := fun i j k => by
    simp only [v]
    rw [ts k j i, ts k i j, ts j i k]
    linear_combination (c * (sg B η k * sg B η i * t j k i - t i j k)) * R.sg_sq j -
      (c * (sg B η k * sg B η j * t i k j + t i j k)) * R.sg_sq i - t i j k * cc
  have shut := (good v hv).mpr solve
  refine ⟨v, hv, ⟨R.unit, R.anti, ?_, R.table, ?_, fun i j => ?_⟩, shut⟩
  swap
  · intro f w hw' h
    have e : ∑ k, f k • other p l v k = ∑ k, f k • p k + ∑ k, f k • mix l (v k) := by
      simp only [other, smul_add, sum_add_distrib]
    obtain ⟨w', hw'', e'⟩ := R.idle_mix (Submodule.sum_mem (idle l) fun k _ =>
      (idle l).smul_mem (f k) (mix_idle (l := l) (v k)) : ∑ k, f k • mix l (v k) ∈ idle l)
    rw [e, e', add_assoc, ← mix_add] at h
    have f0 := (R.free f _ (fun k m => by simp only [Pi.add_apply]; rw [hw' k m, hw'' k m]; ring) h).1
    refine ⟨f0, ?_⟩
    have z : mix l w' = 0 := by rw [← e']; exact sum_eq_zero fun k _ => by rw [f0, zero_smul]
    rw [mix_add, z, zero_add] at h
    exact (R.free f w hw' h).2
  swap
  · obtain ⟨w', -, e⟩ := R.idle_mix (shut i j)
    exact ⟨0, w', by simpa using e⟩
  -- the idle constraints still turn the chosen ones
  intro a b
  let y : ι → Derivation K B B := fun k => com (l a b) (other p l v k) -
    ((d η b k : K) • other p l v a - (d η a k : K) • other p l v b)
  have li : l a b ∈ idle l := Submodule.subset_span ⟨(a, b), rfl⟩
  have hy : ∀ k, y k ∈ idle l := fun k => by
    have e : y k = com (l a b) (mix l (v k)) - ((d η b k : K) • mix l (v a) - (d η a k : K) • mix l (v b)) := by
      simp only [y, other]
      rw [com_swap, com_add, neg_add, ← com_swap, ← com_swap, R.turn, smul_add, smul_add]; abel
    rw [e]
    exact (idle l).sub_mem (R.idle_com li (mix_idle _))
      ((idle l).sub_mem (idle_num (mix_idle _) _) (idle_num (mix_idle _) _))
  choose z hz ez using fun k => R.idle_mix (hy k)
  have std : ∀ i j, com ((d η b i : K) • other p l v a - (d η a i : K) • other p l v b) (other p l v j) ∈ idle l :=
    fun i j => by
      rw [com_sub, com_num, com_num]
      exact (idle l).sub_mem (idle_num (shut _ _) _) (idle_num (shut _ _) _)
  have back : ∀ i j, com (y i) (other p l v j) - com (y j) (other p l v i) ∈ idle l := fun i j => by
    have J := com_jacobi (l a b) (other p l v i) (other p l v j)
    have h1 := R.idle_com li (shut i j)
    rw [J, com_swap (other p l v i) (com _ _)] at h1
    have h2 := (idle l).sub_mem h1 ((idle l).sub_mem (std i j) (std j i))
    convert h2 using 1
    simp only [y, com_sub]; abel
  have part : ∀ i j, com (y i) (other p l v j) - ∑ k, (sg B η j * z i k j) • p k ∈ idle l := fun i j => by
    have := (idle l).add_mem (R.mix_part (hz i) j) (R.idle_com (mix_idle (l := l) (z i)) (mix_idle (v j)))
    rw [ez i]
    convert this using 1
    rw [other, com_swap (mix l (z i)) (p j + _), com_add, com_swap (p j), com_swap (mix l (v j))]; abel
  have z0 := R.none hz fun i j k => by
    have := R.apart (f := fun k => sg B η j * z i k j - sg B η i * z j k i) (by
      have h := (idle l).sub_mem (back i j) ((idle l).sub_mem (part i j) (part j i))
      convert h using 1
      have s : ∑ k, (sg B η j * z i k j - sg B η i * z j k i) • p k =
          ∑ k, (sg B η j * z i k j) • p k - ∑ k, (sg B η i * z j k i) • p k := by
        exact less _ _
      rw [s]; abel) k
    exact sub_eq_zero.mp this
  intro k
  have : y k = 0 := by
    rw [ez k, show z k = 0 from funext fun a => funext fun b => z0 k a b]; simp [mix]
  exact sub_eq_zero.mp this

#print axioms Readings.mix_turn
#print axioms Readings.idle_com
#print axioms Readings.none
#print axioms Readings.settle
end Bend
