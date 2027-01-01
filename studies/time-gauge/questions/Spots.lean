import Space
import Mathlib.Order.Zorn
import Mathlib.Algebra.Order.Group.Lattice
import Mathlib.Algebra.Order.Module.Defs

/- Where does space come from? Here nobody says that there is a space. The bare questions are given, and times for them that may go on in many directions. For some of these directions the energy has a lowest value. This puts the directions in an order. If for any two directions there is a smallest one above both, then there is a space: its places are built from the order, the directions are the functions on it, and there is no other such space. The construction of the places is that of Yosida and Kakutani. -/
namespace Spots
open Set Filter Topology Space
open scoped InnerProductSpace

variable {N : Type*} [AddCommGroup N] [Module ℝ N] [Lattice N]

/-- **A unit.** Every element is below some multiple of `e`, and what is below all positive multiples of `e` is not positive. -/
structure Unit (e : N) : Prop where
  pos : 0 < e
  top : ∀ a, ∃ c : ℝ, a ≤ c • e
  arch : ∀ a, (∀ c : ℝ, 0 < c → a ≤ c • e) → a ≤ 0

/-- What the greatest value on some part of a space is like. -/
structure Top (e : N) (P : N → ℝ) : Prop where
  sup : ∀ a b, P (a ⊔ b) = max (P a) (P b)
  shift : ∀ a (c : ℝ), P (a + c • e) = P a + c
  sub : ∀ a b, P (a + b) ≤ P a + P b
  scale : ∀ a (r : ℝ), 0 ≤ r → P (r • a) = r * P a

variable {e : N} {P : N → ℝ}

theorem Top.zero (h : Top e P) : P 0 = 0 := by have := h.scale 0 0 le_rfl; rwa [zero_smul, zero_mul] at this

theorem Top.low (h : Top e P) (a : N) : -P (-a) ≤ P a := by
  have := h.sub a (-a)
  rw [add_neg_cancel, h.zero] at this
  linarith

/-- Two quantities that get small together. -/
theorem inf_max {I : Type*} [Nonempty I] {A B : I → ℝ} (bA : BddBelow (range A)) (bB : BddBelow (range B)) (dir : ∀ i j, ∃ k, A k ≤ A i ∧ B k ≤ B j) : ⨅ i, max (A i) (B i) = max (⨅ i, A i) (⨅ i, B i) := by
  obtain ⟨a, ha⟩ := bA
  refine le_antisymm (le_of_forall_pos_le_add fun ε ε0 => ?_) (le_ciInf fun i => max_le_max (ciInf_le ⟨a, ha⟩ i) (ciInf_le bB i))
  obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ i, A i) ε0)
  obtain ⟨j, hj⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ i, B i) ε0)
  obtain ⟨k, hk, hk'⟩ := dir i j
  refine (ciInf_le ⟨a, ?_⟩ k).trans ?_
  · rintro _ ⟨i, rfl⟩; exact (ha ⟨i, rfl⟩).trans (le_max_left _ _)
  · rw [← max_add_add_right]
    exact max_le_max (hk.trans hi.le) (hk'.trans hj.le)

theorem inf_add {I : Type*} [Nonempty I] {A : I → ℝ} (bA : BddBelow (range A)) (r : ℝ) : (⨅ i, A i) + r = ⨅ i, (A i + r) := by
  obtain ⟨a, ha⟩ := bA
  refine le_antisymm (le_ciInf fun i => add_le_add_right (ciInf_le ⟨a, ha⟩ i) r) ?_
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun i => ?_
  rw [sub_le_iff_le_add]
  exact ciInf_le ⟨a + r, by rintro _ ⟨i, rfl⟩; exact add_le_add_right (ha ⟨i, rfl⟩) r⟩ i

section order
variable [IsOrderedAddMonoid N]

omit [IsOrderedAddMonoid N] in
theorem Top.mono (h : Top e P) {a b : N} (le : a ≤ b) : P a ≤ P b := by
  have := h.sup a b
  rw [sup_eq_right.mpr le] at this
  rw [this]; exact le_max_left _ _

/-- The greatest value on the part where `b` is greatest. -/
noncomputable def on (P : N → ℝ) (b a : N) : ℝ := ⨅ t : Ici (0 : ℝ), P (a + (t : ℝ) • b) - t * P b

omit [IsOrderedAddMonoid N] in
theorem on_low (h : Top e P) (b a : N) : BddBelow (range fun t : Ici (0 : ℝ) => P (a + (t : ℝ) • b) - t * P b) := by
  refine ⟨-P (-a), ?_⟩
  rintro _ ⟨⟨t, t0⟩, rfl⟩
  have := h.sub (a + t • b) (-a)
  rw [show a + t • b + -a = t • b by abel, h.scale _ _ t0] at this
  show -P (-a) ≤ P (a + t • b) - t * P b
  linarith

omit [IsOrderedAddMonoid N] in
theorem on_anti (h : Top e P) (b a : N) {s t : ℝ} (st : s ≤ t) : P (a + t • b) - t * P b ≤ P (a + s • b) - s * P b := by
  have := h.sub (a + s • b) ((t - s) • b)
  rw [show a + s • b + (t - s) • b = a + t • b by rw [sub_smul]; abel, h.scale _ _ (sub_nonneg.mpr st)] at this
  linarith

omit [IsOrderedAddMonoid N] in
theorem on_le (h : Top e P) (b a : N) {t : ℝ} (t0 : 0 ≤ t) : on P b a ≤ P (a + t • b) - t * P b := ciInf_le (on_low h b a) ⟨t, t0⟩

theorem on_top (h : Top e P) (b : N) : Top e (on P b) where
  sup a a' := by
    unfold on
    rw [← inf_max (on_low h b a) (on_low h b a') fun i j => ⟨⟨max i.1 j.1, le_max_of_le_left (show (0 : ℝ) ≤ i.1 from i.2)⟩, on_anti h b a (le_max_left _ _), on_anti h b a' (le_max_right _ _)⟩]
    refine iInf_congr fun t => ?_
    rw [sup_add, h.sup, max_sub_sub_right]
  shift a c := by
    unfold on
    rw [inf_add (on_low h b a)]
    refine iInf_congr fun t => ?_
    rw [show a + c • e + (t : ℝ) • b = a + (t : ℝ) • b + c • e by abel, h.shift]; ring
  sub a a' := by
    refine le_ciInf_add_ciInf fun s t => ?_
    have s0 : (0 : ℝ) ≤ s := s.2
    have t0 : (0 : ℝ) ≤ t := t.2
    refine (on_le h b (a + a') (add_nonneg s0 t0)).trans ?_
    have := h.sub (a + (s : ℝ) • b) (a' + (t : ℝ) • b)
    rw [show a + (s : ℝ) • b + (a' + (t : ℝ) • b) = a + a' + ((s : ℝ) + t) • b by rw [add_smul]; abel] at this
    linarith
  scale a r r0 := by
    rcases r0.eq_or_lt with z | rp
    · subst z
      rw [zero_smul, zero_mul]
      unfold on
      have : (fun t : Ici (0 : ℝ) => P (0 + (t : ℝ) • b) - t * P b) = fun _ => 0 := funext fun t => by rw [zero_add, h.scale _ _ t.2, sub_self]
      rw [this, ciInf_const]
    · refine le_antisymm ?_ (le_ciInf fun t => ?_)
      · unfold on
        rw [Real.mul_iInf_of_nonneg r0]
        refine le_ciInf fun t => ?_
        have t0 : (0 : ℝ) ≤ t := t.2
        refine (on_le h b (r • a) (mul_nonneg r0 t0)).trans (le_of_eq ?_)
        rw [show r • a + (r * (t : ℝ)) • b = r • (a + (t : ℝ) • b) by rw [smul_add, smul_smul], h.scale _ _ r0]; ring
      · have t0 : (0 : ℝ) ≤ t := t.2
        have := mul_le_mul_of_nonneg_left (on_le h b a (div_nonneg t0 r0)) r0
        refine this.trans (le_of_eq ?_)
        rw [show r • a + (t : ℝ) • b = r • (a + ((t : ℝ) / r) • b) by rw [smul_add, smul_smul, mul_div_cancel₀ _ rp.ne'], h.scale _ _ r0]
        field_simp

/-- A place: a number for every element, that respects sums, multiples, the greater of two, and the unit. -/
def IsSpot (e : N) (φ : N →ₗ[ℝ] ℝ) : Prop := (∀ a b, φ (a ⊔ b) = max (φ a) (φ b)) ∧ φ e = 1

/-- The greatest value on the smallest parts is the value at one place. -/
theorem least (h : Top e P) (min : ∀ Q, Top e Q → (∀ a, Q a ≤ P a) → ∀ a, P a ≤ Q a) : ∃ φ : N →ₗ[ℝ] ℝ, IsSpot e φ ∧ ∀ a, φ a = P a := by
  have add : ∀ a b, P (a + b) = P a + P b := fun a b => by
    refine le_antisymm (h.sub a b) ?_
    have le := on_le h b a le_rfl
    have := (min _ (on_top h b) (fun a => by have := on_le h b a le_rfl; rwa [zero_smul, add_zero, zero_mul, sub_zero] at this) a).trans (on_le h b a zero_le_one)
    rw [one_smul, one_mul] at this
    linarith
  have neg : ∀ a, P (-a) = -P a := fun a => by
    have := add a (-a)
    rw [add_neg_cancel, h.zero] at this
    linarith
  refine ⟨⟨⟨P, add⟩, fun r a => ?_⟩, ⟨h.sup, ?_⟩, fun _ => rfl⟩
  · show P (r • a) = r * P a
    rcases le_total 0 r with r0 | r0
    · exact h.scale a r r0
    · have := h.scale a (-r) (neg_nonneg.mpr r0)
      rw [neg_smul, neg] at this
      linarith
  · show P e = 1
    have := h.shift 0 1
    rwa [zero_add, one_smul, h.zero, zero_add] at this

omit [IsOrderedAddMonoid N] in
/-- Below every such value there is a smallest one. -/
theorem exists_least (h : Top e P) : ∃ Q, Top e Q ∧ (∀ a, Q a ≤ P a) ∧ ∀ Q', Top e Q' → (∀ a, Q' a ≤ Q a) → ∀ a, Q a ≤ Q' a := by
  have chain : ∀ c ⊆ {Q : (N → ℝ)ᵒᵈ | Top e (OrderDual.ofDual Q)}, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ {Q : (N → ℝ)ᵒᵈ | Top e (OrderDual.ofDual Q)}, ∀ z ∈ c, z ≤ ub := fun c hc ch Q₀ h₀ => by
    -- The smallest values along a chain.
    have ne : Nonempty c := ⟨⟨Q₀, h₀⟩⟩
    let F : c → N → ℝ := fun q => OrderDual.ofDual q.1
    have T : ∀ q, Top e (F q) := fun q => hc q.2
    have dir : ∀ p q : c, ∃ r : c, (∀ a, F r a ≤ F p a) ∧ ∀ a, F r a ≤ F q a := fun p q => by
      rcases ch.total p.2 q.2 with l | l
      · exact ⟨q, l, fun _ => le_rfl⟩
      · exact ⟨p, fun _ => le_rfl, l⟩
    have low : ∀ a, BddBelow (range fun q => F q a) := fun a => by
      refine ⟨-F ⟨Q₀, h₀⟩ (-a) , ?_⟩
      rintro _ ⟨q, rfl⟩
      obtain ⟨r, r₁, r₂⟩ := dir q ⟨Q₀, h₀⟩
      have := (T r).low a
      linarith [r₁ a, r₂ (-a)]
    refine ⟨OrderDual.toDual fun a => ⨅ q, F q a, ?_, fun q hq a => ciInf_le (low a) ⟨q, hq⟩⟩
    exact {
      sup := fun a b => by
        show ⨅ q, F q (a ⊔ b) = max (⨅ q, F q a) (⨅ q, F q b)
        rw [← inf_max (low a) (low b) fun p q => (dir p q).imp fun r hr => ⟨hr.1 a, hr.2 b⟩]
        exact iInf_congr fun q => (T q).sup a b
      shift := fun a r => by
        show ⨅ q, F q (a + r • e) = (⨅ q, F q a) + r
        rw [inf_add (low a)]
        exact iInf_congr fun q => (T q).shift a r
      sub := fun a b => by
        refine le_ciInf_add_ciInf fun p q => ?_
        obtain ⟨r, hr, hr'⟩ := dir p q
        exact (ciInf_le (low _) r).trans (((T r).sub a b).trans (add_le_add (hr a) (hr' b)))
      scale := fun a r r0 => by
        show ⨅ q, F q (r • a) = r * ⨅ q, F q a
        rw [Real.mul_iInf_of_nonneg r0]
        exact iInf_congr fun q => (T q).scale a r r0 }
  obtain ⟨Q, le, max⟩ := zorn_le_nonempty₀ _ chain (OrderDual.toDual P) h
  exact ⟨OrderDual.ofDual Q, max.prop, le, fun Q' h' l => max.le_of_ge (y := OrderDual.toDual Q') h' l⟩

variable [PosSMulMono ℝ N]

/-- The least multiple of the unit that is above `a`. -/
noncomputable def most (e a : N) : ℝ := sInf {c : ℝ | a ≤ c • e}

theorem Unit.rises (u : Unit e) {r s : ℝ} (h : r • e ≤ s • e) : r ≤ s := by
  by_contra no
  push_neg at no
  have a : (0 : N) ≤ (r - s) • e := by have := smul_le_smul_of_nonneg_left u.pos.le (sub_pos.mpr no).le; rwa [smul_zero] at this
  have b : (r - s) • e ≤ 0 := by rw [sub_smul]; exact sub_nonpos.mpr h
  rcases smul_eq_zero.mp (le_antisymm b a) with z | z
  · linarith
  · exact u.pos.ne' z

theorem Unit.up (u : Unit e) {r s : ℝ} (h : r ≤ s) : r • e ≤ s • e := by
  have := smul_le_smul_of_nonneg_left u.pos.le (sub_nonneg.mpr h)
  rw [smul_zero, sub_smul] at this
  exact sub_nonneg.mp this

theorem Unit.low (u : Unit e) (a : N) : BddBelow {c : ℝ | a ≤ c • e} := by
  obtain ⟨c, hc⟩ := u.top (-a)
  refine ⟨-c, fun s hs => u.rises ?_⟩
  rw [neg_smul]
  exact (neg_le.mp hc).trans hs

theorem Unit.most_le (u : Unit e) {a : N} {c : ℝ} : most e a ≤ c ↔ a ≤ c • e := by
  refine ⟨fun h => ?_, fun h => csInf_le (u.low a) h⟩
  have : a - most e a • e ≤ 0 := u.arch _ fun r r0 => by
    obtain ⟨s, hs, lt⟩ := exists_lt_of_csInf_lt (u.top a) (lt_add_of_pos_right (most e a) r0)
    have := (show a ≤ s • e from hs).trans (u.up lt.le)
    rw [add_smul] at this
    exact sub_le_iff_le_add'.mpr this
  exact (sub_nonpos.mp this).trans (u.up h)

theorem Unit.le_most (u : Unit e) (a : N) : a ≤ most e a • e := u.most_le.mp le_rfl

theorem Unit.top_most (u : Unit e) : Top e (most e) where
  sup a b := le_antisymm (u.most_le.mpr (sup_le ((u.le_most a).trans (u.up (le_max_left _ _))) ((u.le_most b).trans (u.up (le_max_right _ _)))))
    (max_le (u.most_le.mpr (le_sup_left.trans (u.le_most _))) (u.most_le.mpr (le_sup_right.trans (u.le_most _))))
  shift a c := le_antisymm (u.most_le.mpr (by rw [add_smul]; exact add_le_add_right (u.le_most a) _)) (by
    have : most e a ≤ most e (a + c • e) - c := u.most_le.mpr (by rw [sub_smul]; exact le_sub_iff_add_le.mpr (u.le_most _))
    linarith)
  sub a b := u.most_le.mpr (by rw [add_smul]; exact add_le_add (u.le_most a) (u.le_most b))
  scale a r r0 := by
    have one : ∀ a (r : ℝ), 0 ≤ r → most e (r • a) ≤ r * most e a := fun a r r0 => u.most_le.mpr (by rw [mul_smul]; exact smul_le_smul_of_nonneg_left (u.le_most a) r0)
    refine le_antisymm (one a r r0) ?_
    rcases r0.eq_or_lt with z | rp
    · subst z
      have : (0 : N) ≤ most e (0 : N) • e := u.le_most 0
      rw [zero_mul, zero_smul]
      exact u.rises (by rwa [zero_smul])
    · have := one (r • a) r⁻¹ (inv_nonneg.mpr r0)
      rw [smul_smul, inv_mul_cancel₀ rp.ne', one_smul] at this
      have := mul_le_mul_of_nonneg_left this r0
      rwa [← mul_assoc, mul_inv_cancel₀ rp.ne', one_mul] at this

/-- **There are enough places.** Every element has its greatest value at some place. -/
theorem spot (u : Unit e) (a : N) : ∃ φ : N →ₗ[ℝ] ℝ, IsSpot e φ ∧ φ a = most e a := by
  have h := u.top_most
  obtain ⟨Q, q, le, mi⟩ := exists_least (on_top h a)
  obtain ⟨φ, hφ, eq⟩ := least q mi
  refine ⟨φ, hφ, le_antisymm ?_ ?_⟩
  · rw [eq]
    have := (le a).trans (on_le h a a le_rfl)
    rwa [zero_smul, add_zero, zero_mul, sub_zero] at this
  · have := (le (-a)).trans (on_le h a (-a) zero_le_one)
    rw [one_smul, neg_add_cancel, h.zero, one_mul, zero_sub, ← eq, map_neg] at this
    linarith

end order

/-- **The space.** Its places are the numbers-for-all-directions that respect sums, multiples, the greater of two, and the unit. Two places are near each other if they give nearly the same numbers. -/
def Space (e : N) : Type _ := {φ : N →ₗ[ℝ] ℝ // IsSpot e φ}

instance : TopologicalSpace (Space e) := TopologicalSpace.induced (fun φ a => φ.1 a) inferInstance

theorem embedded : IsEmbedding fun (φ : Space e) (a : N) => φ.1 a := ⟨⟨rfl⟩, fun _ _ h => Subtype.ext (LinearMap.ext fun a => congrFun h a)⟩

instance : T2Space (Space e) := (embedded (e := e)).t2Space

/-- Every direction is a function on the space, without jumps. -/
def read (e : N) : N →ₗ[ℝ] C(Space e, ℝ) where
  toFun a := ⟨fun φ => φ.1 a, (continuous_apply a).comp embedded.continuous⟩
  map_add' a b := ContinuousMap.ext fun φ => φ.1.map_add a b
  map_smul' r a := ContinuousMap.ext fun φ => φ.1.map_smul r a

section closed
variable [IsOrderedAddMonoid N] [PosSMulMono ℝ N]

omit [IsOrderedAddMonoid N] [PosSMulMono ℝ N] in
theorem IsSpot.mono {φ : N →ₗ[ℝ] ℝ} (h : IsSpot e φ) {a b : N} (le : a ≤ b) : φ a ≤ φ b := by
  have := h.1 a b
  rw [sup_eq_right.mpr le] at this
  rw [this]; exact le_max_left _ _

theorem IsSpot.le {φ : N →ₗ[ℝ] ℝ} (h : IsSpot e φ) (u : Unit e) (a : N) : φ a ≤ most e a := by
  have := h.mono (u.le_most a)
  rwa [map_smul, h.2, smul_eq_mul, mul_one] at this

/-- The space is closed. -/
theorem compact (u : Unit e) : CompactSpace (Space e) := by
  refine isCompact_univ_iff.mp (embedded.isCompact_iff.mpr ?_)
  have box : IsCompact (univ.pi fun a : N => Icc (-most e (-a)) (most e a)) := isCompact_univ_pi fun a => isCompact_Icc
  refine box.of_isClosed_subset ?_ ?_
  · -- The conditions on a place are kept in limits.
    have eq : (fun (φ : Space e) (a : N) => φ.1 a) '' univ = {F : N → ℝ | (∀ a b, F (a + b) = F a + F b) ∧ (∀ (r : ℝ) a, F (r • a) = r * F a) ∧ (∀ a b, F (a ⊔ b) = max (F a) (F b)) ∧ F e = 1} := by
      ext F
      constructor
      · rintro ⟨φ, -, rfl⟩
        exact ⟨φ.1.map_add, φ.1.map_smul, φ.2.1, φ.2.2⟩
      · rintro ⟨h₁, h₂, h₃, h₄⟩
        exact ⟨⟨⟨⟨F, h₁⟩, h₂⟩, h₃, h₄⟩, mem_univ _, rfl⟩
    rw [eq]
    simp only [setOf_and, setOf_forall]
    have c : ∀ a : N, Continuous fun F : N → ℝ => F a := fun a => continuous_apply a
    exact (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (c _) ((c _).add (c _))).inter
      ((isClosed_iInter fun r => isClosed_iInter fun a => isClosed_eq (c _) (continuous_const.mul (c _))).inter
        ((isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (c _) ((c _).max (c _))).inter (isClosed_eq (c _) continuous_const)))
  · rintro _ ⟨φ, -, rfl⟩ a -
    refine ⟨?_, φ.2.le u a⟩
    have := φ.2.le u (-a)
    rw [map_neg] at this
    show -most e (-a) ≤ φ.1 a
    linarith

/-- **A direction is nowhere negative on the space if and only if it is not below zero.** -/
theorem order (u : Unit e) (a : N) : 0 ≤ a ↔ ∀ φ, 0 ≤ read e a φ := by
  refine ⟨fun h φ => by have := φ.2.mono h; rwa [map_zero] at this, fun h => ?_⟩
  obtain ⟨φ, hφ, eq⟩ := spot u (-a)
  have := h ⟨φ, hφ⟩
  have : 0 ≤ φ a := this
  rw [map_neg] at eq
  have := u.most_le.mp (show most e (-a) ≤ 0 by linarith)
  rw [zero_smul] at this
  exact neg_nonpos.mp this

theorem inj (u : Unit e) : Function.Injective (read e) := fun a b h => by
  have key : ∀ a b : N, read e a = read e b → 0 ≤ a - b := fun a b h => (order u _).mpr fun φ => by rw [map_sub, h, sub_self]; exact le_rfl
  exact le_antisymm (sub_nonneg.mp (key b a h.symm)) (sub_nonneg.mp (key a b h))

end closed

section only
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [Lattice M] {e' : M} [IsOrderedAddMonoid N] [PosSMulMono ℝ N] [IsOrderedAddMonoid M] [PosSMulMono ℝ M]

omit [PosSMulMono ℝ N] [PosSMulMono ℝ M] in
/-- A linear map that keeps the order keeps the greater of two. -/
theorem keep_sup {S : N ≃ₗ[ℝ] M} (h : ∀ a, 0 ≤ a ↔ 0 ≤ S a) (a b : N) : S (a ⊔ b) = S a ⊔ S b := by
  have le : ∀ a b, a ≤ b ↔ S a ≤ S b := fun a b => by rw [← sub_nonneg, h, map_sub, sub_nonneg]
  refine le_antisymm ?_ (sup_le ((le _ _).mp le_sup_left) ((le _ _).mp le_sup_right))
  have : a ⊔ b ≤ S.symm (S a ⊔ S b) := sup_le ((le _ _).mpr (by rw [S.apply_symm_apply]; exact le_sup_left)) ((le _ _).mpr (by rw [S.apply_symm_apply]; exact le_sup_right))
  have := (le _ _).mp this
  rwa [S.apply_symm_apply] at this

omit [PosSMulMono ℝ M] in
/-- A place of the one order is a place of the other one, up to a factor. -/
theorem carried {S : N ≃ₗ[ℝ] M} (h : ∀ a, 0 ≤ a ↔ 0 ≤ S a) (u : Unit e) (φ : Space e') : 0 < φ.1 (S e) ∧ IsSpot e ((φ.1 (S e))⁻¹ • φ.1.comp S.toLinearMap) := by
  have pos : 0 < φ.1 (S e) := by
    obtain ⟨c, hc⟩ := u.top (S.symm e')
    have c1 : S.symm e' ≤ max c 1 • e := hc.trans (u.up (le_max_left _ _))
    have := (h _).mp (sub_nonneg.mpr c1)
    rw [map_sub, map_smul, S.apply_symm_apply] at this
    have := φ.2.mono (sub_nonneg.mp this)
    rw [φ.2.2, map_smul, smul_eq_mul] at this
    by_contra no
    push_neg at no
    nlinarith [le_max_right c 1]
  refine ⟨pos, fun a b => ?_, ?_⟩
  · show (φ.1 (S e))⁻¹ * φ.1 (S (a ⊔ b)) = max ((φ.1 (S e))⁻¹ * φ.1 (S a)) ((φ.1 (S e))⁻¹ * φ.1 (S b))
    rw [keep_sup h, φ.2.1, mul_max_of_nonneg _ _ (inv_nonneg.mpr pos.le)]
  · exact inv_mul_cancel₀ pos.ne'

/-- **There is no other such space.** A linear map that keeps the order moves the places of the one space to the places of the other one, near ones to near ones, and gives a positive factor at every place. -/
theorem only {S : N ≃ₗ[ℝ] M} (h : ∀ a, 0 ≤ a ↔ 0 ≤ S a) (u : Unit e) (u' : Unit e') : ∃ τ : Space e' ≃ₜ Space e, (∀ y, 0 < read e' (S e) y) ∧ ∀ a y, read e' (S a) y = read e' (S e) y * read e a (τ y) := by
  have h' : ∀ b, 0 ≤ b ↔ 0 ≤ S.symm b := fun b => by rw [h (S.symm b), S.apply_symm_apply]
  let τ : Space e' → Space e := fun φ => ⟨_, (carried h u φ).2⟩
  let σ : Space e → Space e' := fun φ => ⟨_, (carried (S := S.symm) h' u' φ).2⟩
  have ct : Continuous τ := embedded.continuous_iff.mpr (continuous_pi fun a => ((read e' (S e)).continuous.inv₀ fun φ => (carried h u φ).1.ne').mul (read e' (S a)).continuous)
  have cs : Continuous σ := embedded.continuous_iff.mpr (continuous_pi fun a => ((read e (S.symm e')).continuous.inv₀ fun φ => (carried (S := S.symm) h' u' φ).1.ne').mul (read e (S.symm a)).continuous)
  have a : ∀ φ, σ (τ φ) = φ := fun φ => Subtype.ext (LinearMap.ext fun a => by
    show ((φ.1 (S e))⁻¹ * φ.1 (S (S.symm e')))⁻¹ * ((φ.1 (S e))⁻¹ * φ.1 (S (S.symm a))) = φ.1 a
    have := (carried h u φ).1.ne'
    rw [S.apply_symm_apply, S.apply_symm_apply, φ.2.2]; field_simp)
  have b : ∀ φ, τ (σ φ) = φ := fun φ => Subtype.ext (LinearMap.ext fun a => by
    show ((φ.1 (S.symm e'))⁻¹ * φ.1 (S.symm (S e)))⁻¹ * ((φ.1 (S.symm e'))⁻¹ * φ.1 (S.symm (S a))) = φ.1 a
    have := (carried (S := S.symm) h' u' φ).1.ne'
    rw [S.symm_apply_apply, S.symm_apply_apply, φ.2.2]; field_simp)
  refine ⟨⟨⟨τ, σ, a, b⟩, ct, cs⟩, fun y => (carried h u y).1, fun a y => ?_⟩
  show y.1 (S a) = y.1 (S e) * ((y.1 (S e))⁻¹ * y.1 (S a))
  rw [mul_inv_cancel_left₀ (carried h u y).1.ne']

end only

section questions
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {R Q N M : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [Lattice N] [IsOrderedAddMonoid N] [PosSMulMono ℝ N] [NormedAddCommGroup M] [NormedSpace ℝ M] [Lattice M] [IsOrderedAddMonoid M] [PosSMulMono ℝ M]
variable {E : R → Q → J →L[ℂ] J} {D : R → R → ℝ} {t : R → N} {t' : R → M} {V : N → J →ₗᵢ[ℂ] J} {V' : M → J →ₗᵢ[ℂ] J}

/-- **Space comes out of the bare questions, and nobody has to say that there is one.** Let there be times for the questions that may go on in many directions. Call a direction upward if the energy that belongs to it has a lowest value, and let this order the directions so that any two of them have a smallest one above both. Let `e` be a direction such that every direction is below some multiple of it.
    Then there is a closed space. Its places are built from the order. Every direction `n` of time is a function on it: how fast the clock at every place goes on. The direction is upward if and only if no clock goes back.
    And the space is the only one: another such account of the same questions, with its own directions and its own unit `e'`, gives the same places, with the same ones near each other, and the same times at each place, up to the zero point and the unit. -/
theorem arises [Nontrivial J] (whole : Whole E) (a : Times E D t V) (ground : ∀ n, Floor (fun s => V (s • n)) ↔ 0 ≤ n) {e : N} (u : Unit e) :
    (CompactSpace (Space e) ∧ Function.Injective (read e) ∧ ∀ n, Floor (fun s => V (s • n)) ↔ ∀ x, 0 ≤ read e n x) ∧
    ∀ {e' : M}, Unit e' → Times E D t' V' → (∀ n, Floor (fun s => V' (s • n)) ↔ 0 ≤ n) →
      ∃ (τ : Space e' ≃ₜ Space e) (b h : C(Space e', ℝ)), (∀ y, 0 < h y) ∧ ∀ r y, read e' (t' r) y = b y + h y * read e (t r) (τ y) := by
  refine ⟨⟨compact u, inj u, fun n => (ground n).trans (order u n)⟩, fun {e'} u' a' ground' => ?_⟩
  obtain ⟨b, S, hS⟩ := Straight.one_time a.fits a'.fits
  have back : ∀ r, t r = S.symm (-b) + S.symm (t' r) := fun r => by rw [hS, map_add, S.symm_apply_apply, map_neg]; abel
  have order : ∀ n, 0 ≤ n ↔ 0 ≤ S.toLinearEquiv n := fun n => by
    rw [← ground, ← ground']
    refine ⟨fun l => same_ground whole a a' hS n l, fun l => ?_⟩
    have := same_ground whole a' a back (S n) l
    rwa [S.symm_apply_apply] at this
  obtain ⟨τ, pos, eq⟩ := only order u u'
  exact ⟨τ, read e' b, read e' (S e), pos, fun r y => by rw [hS, map_add]; show read e' b y + read e' (S (t r)) y = _; rw [show read e' (S (t r)) y = _ from eq (t r) y]; rfl⟩

end questions

#print axioms spot
#print axioms compact
#print axioms order
#print axioms only
#print axioms arises
end Spots
