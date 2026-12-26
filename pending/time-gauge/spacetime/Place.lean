import Table
import Mathlib.Algebra.Module.LinearMap.End

/- The space that the constraints move. It is made from the constraints and
   their commutators alone. -/
namespace Place
open Finset Table

variable {K G ι : Type*} [Field K] [AddCommGroup G] [Module K G] [Fintype ι] [DecidableEq ι]
  {b : G →ₗ[K] G →ₗ[K] G} {see : G →ₗ[K] (ι → K)} {η : ι → K} {l : ι → ι → G}

/-- The interval of two differences. -/
def gap (η : ι → K) (v w : ι → K) : K := ∑ i, η i * v i * w i

/-- A form on lists of coordinates with one more number. The points with
    value one are a space of constant curvature. -/
def dist (η : ι → K) (Λ : K) (x y : (ι → K) × K) : K := x.2 * y.2 - Λ * gap η x.1 y.1

omit [DecidableEq ι] in
theorem gap_symm (η v w : ι → K) : gap η v w = gap η w v := sum_congr rfl fun i _ => by ring
omit [DecidableEq ι] in
theorem gap_add (η u v w : ι → K) : gap η u (v + w) = gap η u v + gap η u w := by
  unfold gap; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
omit [DecidableEq ι] in
theorem gap_smul (η u v : ι → K) (c : K) : gap η u (c • v) = c * gap η u v := by
  unfold gap; rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

/-- The constraint with given numbers of the chosen ones. -/
def put (p : ι → G) : (ι → K) →ₗ[K] G := ∑ i, (LinearMap.proj i).smulRight (p i)

omit [DecidableEq ι] in
theorem put_apply (p : ι → G) (v : ι → K) : put p v = ∑ i, v i • p i := by simp [put]

/-- What is known once the table is forced. -/
structure Known (b : G →ₗ[K] G →ₗ[K] G) (see : G →ₗ[K] (ι → K)) (η : ι → K) (l : ι → ι → G) (p : ι → G)
    (Λ : K) : Prop where
  pattern : Pattern b see η l
  sees : ∀ k, see (p k) = fun r => δ r k
  mixed : ∀ i j k, b (l i j) (p k) = d η j k • p i - d η i k • p j
  pair : ∀ i j, b (p i) (p j) = Λ • l i j

variable {p : ι → G} {Λ : K}

theorem Known.see_put (N : Known b see η l p Λ) (v : ι → K) : see (put p v) = v := by
  rw [put_apply, map_sum]
  funext r
  rw [Finset.sum_apply, sum_eq_single r (fun i _ h => by
    rw [map_smul, N.sees, Pi.smul_apply, δ, if_neg (Ne.symm h), smul_zero]) (by simp)]
  rw [map_smul, N.sees, Pi.smul_apply, δ, if_pos rfl, smul_eq_mul, mul_one]

theorem Known.rest (N : Known b see η l p Λ) (x : G) : see (x - put p (see x)) = 0 := by
  rw [map_sub, N.see_put, sub_self]

theorem Known.turn_put (N : Known b see η l p Λ) (i j : ι) (v : ι → K) :
    b (l i j) (put p v) = put p (turn η i j v) := by
  have L : b (l i j) (put p v) = (η j * v j) • p i - (η i * v i) • p j := by
    rw [put_apply, map_sum]
    simp only [map_smul, N.mixed, smul_sub, sum_sub_distrib, smul_smul]
    congr 1
    · rw [sum_eq_single j (fun k _ h => by rw [d, δ, if_neg (Ne.symm h)]; simp) (by simp), d, δ, if_pos rfl,
        mul_one, mul_comm]
    · rw [sum_eq_single i (fun k _ h => by rw [d, δ, if_neg (Ne.symm h)]; simp) (by simp), d, δ, if_pos rfl,
        mul_one, mul_comm]
  rw [L, put_apply]
  simp only [turn, sub_smul, sum_sub_distrib]
  congr 1
  · rw [sum_eq_single i (fun k _ h => by rw [δ, if_neg h]; simp) (by simp), δ, if_pos rfl, one_mul]
  · rw [sum_eq_single j (fun k _ h => by rw [δ, if_neg h]; simp) (by simp), δ, if_pos rfl, one_mul]

/-- An idle constraint takes chosen constraints to chosen constraints. -/
theorem Known.idle_put (N : Known b see η l p Λ) {h : G} (hh : see h = 0) (v : ι → K) :
    b h (put p v) = put p (see (b h (put p v))) := by
  refine LinearMap.eqOn_span (f := b.flip (put p v)) (g := put p ∘ₗ see ∘ₗ b.flip (put p v)) ?_ (N.pattern.all h hh)
  rintro _ ⟨q, rfl⟩
  show b (l q.1 q.2) (put p v) = put p (see (b (l q.1 q.2) (put p v)))
  rw [N.turn_put, N.see_put]

/-- An idle constraint keeps the interval. -/
theorem Known.idle_gap (N : Known b see η l p Λ) {h : G} (hh : see h = 0) (v w : ι → K) :
    gap η (see (b h (put p v))) w + gap η v (see (b h (put p w))) = 0 := by
  let f : G →ₗ[K] K :=
    { toFun := fun h => gap η w (see (b h (put p v))) + gap η v (see (b h (put p w)))
      map_add' := fun x y => by simp only [map_add, LinearMap.add_apply, gap_add]; ring
      map_smul' := fun c x => by
        simp only [map_smul, LinearMap.smul_apply, gap_smul, smul_eq_mul, RingHom.id_apply]; ring }
  rw [gap_symm]
  refine LinearMap.eqOn_span (f := f) (g := 0) ?_ (N.pattern.all h hh)
  rintro _ ⟨q, rfl⟩
  show gap η w (see (b (l q.1 q.2) (put p v))) + gap η v (see (b (l q.1 q.2) (put p w))) = 0
  have e : ∀ v w : ι → K, gap η w (turn η q.1 q.2 v) =
      η q.1 * w q.1 * (η q.2 * v q.2) - η q.2 * w q.2 * (η q.1 * v q.1) := fun v w => by
    unfold gap turn
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    · rw [sum_eq_single q.1 (fun k _ h => by rw [δ, if_neg h]; ring) (by simp), δ, if_pos rfl, one_mul]
    · rw [sum_eq_single q.2 (fun k _ h => by rw [δ, if_neg h]; ring) (by simp), δ, if_pos rfl, one_mul]
  rw [N.turn_put, N.turn_put, N.see_put, N.see_put, e, e]; ring

theorem Known.pair_idle (N : Known b see η l p Λ) (v w : ι → K) : see (b (put p v) (put p w)) = 0 := by
  rw [put_apply, put_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, N.pair, N.pattern.idle, smul_zero,
    sum_const_zero]

/-- The commutator of two chosen constraints turns one into the other. -/
theorem Known.pair_put (N : Known b see η l p Λ) (v w y : ι → K) :
    see (b (b (put p v) (put p w)) (put p y)) = Λ • (gap η w y • v - gap η v y • w) := by
  have e : b (put p v) (put p w) = ∑ i, ∑ j, (v i * w j * Λ) • l i j := by
    rw [put_apply, put_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, N.pair, smul_smul, smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by congr 1; ring
  rw [e]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, N.turn_put, N.see_put]
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, turn, mul_sub, sum_sub_distrib, gap]
  congr 1
  · rw [sum_eq_single r (fun i _ h => sum_eq_zero fun j _ => by rw [δ, if_neg (Ne.symm h)]; ring) (by simp),
      sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => by rw [δ, if_pos rfl]; ring
  · rw [sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single r (fun j _ h => by rw [δ, if_neg (Ne.symm h)]; ring) (by simp), δ, if_pos rfl]; ring

/-- What a constraint does to a point. -/
def move (b : G →ₗ[K] G →ₗ[K] G) (see : G →ₗ[K] (ι → K)) (η : ι → K) (p : ι → G) (Λ : K) :
    G →ₗ[K] Module.End K ((ι → K) × K) where
  toFun x :=
    { toFun := fun w => (w.2 • see x + see (b (x - put p (see x)) (put p w.1)), Λ * gap η (see x) w.1)
      map_add' := fun v w => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.snd_add, map_add]; module
        · simp only [Prod.fst_add, Prod.snd_add, gap_add]; ring
      map_smul' := fun c w => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; module
        · simp only [Prod.smul_fst, Prod.smul_snd, gap_smul, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' x y := LinearMap.ext fun w => by
    refine Prod.ext ?_ ?_
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, map_add, map_sub,
        LinearMap.sub_apply]
      module
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.snd_add, map_add]
      rw [gap_symm, gap_add, gap_symm η w.1, gap_symm η w.1]; ring
  map_smul' c x := LinearMap.ext fun w => by
    refine Prod.ext ?_ ?_
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, map_smul, map_sub,
        LinearMap.sub_apply, RingHom.id_apply]
      module
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_snd, map_smul, smul_eq_mul,
        RingHom.id_apply]
      rw [gap_symm, gap_smul, gap_symm η w.1]; ring

omit [DecidableEq ι] in
theorem move_apply (x : G) (w : (ι → K) × K) : move b see η p Λ x w =
    (w.2 • see x + see (b (x - put p (see x)) (put p w.1)), Λ * gap η (see x) w.1) := rfl

/-- The motions have the commutators of the constraints. -/
theorem Known.move_comm (N : Known b see η l p Λ) (x y : G) : move b see η p Λ (b x y) =
    move b see η p Λ x * move b see η p Λ y - move b see η p Λ y * move b see η p Λ x := by
  obtain ⟨a, h, hh, rfl⟩ : ∃ a h, see h = 0 ∧ x = put p a + h := ⟨see x, _, N.rest x, by abel⟩
  obtain ⟨c, k, hk, rfl⟩ : ∃ c k, see k = 0 ∧ y = put p c + k := ⟨see y, _, N.rest y, by abel⟩
  have sa : see (put p a + h) = a := by rw [map_add, N.see_put, hh, add_zero]
  have sc : see (put p c + k) = c := by rw [map_add, N.see_put, hk, add_zero]
  have hk0 : see (b h k) = 0 := N.pattern.idle_idle hh hk
  -- the commutator, split in the same way
  have e : b (put p a + h) (put p c + k) =
      put p (see (b h (put p c)) - see (b k (put p a))) + (b (put p a) (put p c) + b h k) := by
    rw [map_sub, ← N.idle_put hh, ← N.idle_put hk, N.pattern.laws.swap k (put p a)]
    simp only [map_add, LinearMap.add_apply]; abel
  have se : see (b (put p a + h) (put p c + k)) = see (b h (put p c)) - see (b k (put p a)) := by
    rw [e, map_add, N.see_put, map_add, N.pair_idle, hk0, add_zero, add_zero]
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, s⟩ := w
  have jac : see (b (b h k) (put p v)) =
      see (b h (put p (see (b k (put p v))))) - see (b k (put p (see (b h (put p v))))) := by
    rw [← N.idle_put hk, ← N.idle_put hh, N.pattern.laws.jacobi h k, map_add]; abel
  simp only [LinearMap.sub_apply, Module.End.mul_apply, move_apply, se, sa, sc]
  rw [e]
  simp only [add_sub_cancel_left, map_add, LinearMap.add_apply, N.pair_put, jac]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, map_smul]; module
  · simp only [Prod.snd_sub, gap_add, gap_smul]
    have h1 := N.idle_gap hh c v
    have h2 := N.idle_gap hk a v
    have h3 : gap η (see (b h (put p c)) - see (b k (put p a))) v =
        gap η (see (b h (put p c))) v - gap η (see (b k (put p a))) v := by
      unfold gap; rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
    rw [h3, gap_symm η a c]
    linear_combination Λ * h1 - Λ * h2

/-- **The space.** The constraints move the points of a space with as many
    dimensions as there are independent interactions. The motions have the
    commutators of the constraints and leave nothing out. They keep a form,
    so that the points with value one are a space of constant curvature, and
    they keep the interval of differences. Every direction in this space is
    the direction of some constraint. A
    constraint changes a reading in the way in which it moves one point of
    the space. So the constraints without interaction are those that leave
    this point where it is, and they tell it from all other points but its
    opposite. -/
theorem space [CharZero K] (P : Pattern b see η l) (four : 4 ≤ Fintype.card ι) :
    ∃ (Λ : K) (motion : G →ₗ[K] Module.End K ((ι → K) × K)),
      (∀ x y, motion (b x y) = motion x * motion y - motion y * motion x) ∧
      Function.Injective motion ∧
      (∀ x w, dist η Λ w (motion x w) = 0) ∧
      (∀ x v, gap η v (motion x (v, 0)).1 = 0) ∧
      (∀ w u, dist η Λ w w = 1 → dist η Λ w u = 0 → ∃ x, motion x w = u) ∧
      (∀ x, motion x (0, 1) = (see x, 0)) ∧
      ∀ w, dist η Λ w w = 1 → ((∀ h, see h = 0 → motion h w = 0) ↔ w = (0, 1) ∨ w = (0, -1)) := by
  obtain ⟨p, Λ, sees, mixed, pair⟩ := P.forced four
  have N : Known b see η l p Λ := ⟨P, sees, mixed, pair⟩
  have base : ∀ x, move b see η p Λ x (0, 1) = (see x, 0) := fun x => by
    rw [move_apply]
    refine Prod.ext ?_ ?_
    · simp
    · simp [gap]
  have turned : ∀ x v, gap η v (see (b (x - put p (see x)) (put p v))) = 0 := fun x v => by
    have h1 := N.idle_gap (N.rest x) v v
    rw [gap_symm] at h1
    have : (2 : K) * gap η v (see (b (x - put p (see x)) (put p v))) = 0 := by rw [two_mul]; exact h1
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  refine ⟨Λ, move b see η p Λ, N.move_comm, ?_, fun x w => ?_, fun x v => ?_, fun w u hw hu => ?_, base, fun w hw => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have sx : see x = 0 := by
      have := LinearMap.congr_fun hx (0, 1)
      rw [base] at this
      exact congrArg Prod.fst this
    refine P.hidden x sx fun z => ?_
    have := congrArg Prod.fst (LinearMap.congr_fun hx (see z, 0))
    rw [move_apply, sx, map_zero, sub_zero, smul_zero, zero_add] at this
    have h2 : see (b x (z - put p (see z))) = 0 := P.idle_idle sx (N.rest z)
    rw [map_sub, map_sub, sub_eq_zero] at h2
    exact h2.trans this
  · rw [move_apply, dist, gap_add, gap_smul, turned, gap_symm η w.1]; ring
  · rw [move_apply, zero_smul, zero_add, turned]
  · obtain ⟨v, s⟩ := w
    obtain ⟨u, t⟩ := u
    have hw : s * s - Λ * gap η v v = 1 := hw
    have hu : s * t - Λ * gap η v u = 0 := hu
    let a := s • u - t • v
    refine ⟨put p a - b (put p u) (put p v), ?_⟩
    have sx : see (put p a - b (put p u) (put p v)) = a := by rw [map_sub, N.see_put, N.pair_idle, sub_zero]
    rw [move_apply, sx, sub_sub_cancel_left, map_neg, LinearMap.neg_apply, map_neg, N.pair_put]
    refine Prod.ext ?_ ?_
    · show s • (s • u - t • v) + -(Λ • (gap η v v • u - gap η u v • v)) = u
      rw [gap_symm η u v]
      calc _ = (s * s - Λ * gap η v v) • u - (s * t - Λ * gap η v u) • v := by module
        _ = u := by rw [hw, hu]; module
    · show Λ * gap η (s • u - t • v) v = t
      have : gap η (s • u - t • v) v = s * gap η v u - t * gap η v v := by
        rw [gap_symm, sub_eq_add_neg, ← neg_smul, gap_add, gap_smul, gap_smul]; ring
      rw [this]
      linear_combination t * hw - s * hu
  · constructor
    · intro h
      obtain ⟨v, s⟩ := w
      have v0 : v = 0 := by
        funext j
        obtain ⟨i, hi⟩ := fresh ({j} : Finset ι) (by rw [card_singleton]; omega)
        have ij : i ≠ j := fun e => hi (by rw [e]; exact mem_singleton_self j)
        have := congrArg Prod.fst (h (l i j) (P.idle i j))
        rw [move_apply, P.idle, map_zero, sub_zero, N.turn_put, N.see_put, smul_zero, zero_add] at this
        have := congrFun this i
        simp only [turn, δ, if_true, if_neg ij, zero_mul, sub_zero, one_mul] at this
        exact (mul_eq_zero.mp this).resolve_left (P.ne j)
      subst v0
      have : s * s = 1 := by simpa [dist, gap] using hw
      rcases mul_self_eq_one_iff.mp this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) h hh
      · rw [base, hh]; rfl
      · have : ((0 : ι → K), (-1 : K)) = -(0, 1) := by simp
        rw [this, map_neg, base, hh]; simp

#print axioms Known.idle_put
#print axioms Known.idle_gap
#print axioms Known.pair_put
#print axioms Known.move_comm
#print axioms space
end Place
