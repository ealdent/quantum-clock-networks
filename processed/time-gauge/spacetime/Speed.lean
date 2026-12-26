import Model
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.Deriv.Slope

/- What decides whether there is a largest speed. The order is not assumed
   to be closed here, so that Newton's order is allowed: later at any
   distance. -/
namespace Speed
open Set Later Round Light Arise Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Set (ι → ℝ)}

/-- A notion of later without a condition on limits. -/
structure Loose (C : Set (ι → ℝ)) : Prop where
  add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
  scale : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ C, r • x ∈ C
  noloop : ∀ x ∈ C, -x ∈ C → x = 0
  room : (interior C).Nonempty

omit [Fintype ι] [DecidableEq ι] in
theorem Loose.convex (O : Loose C) : Convex ℝ C := fun x hx y hy a b ha hb _ =>
  O.add _ (O.scale a ha x hx) _ (O.scale b hb y hy)

/-- The differences that are both nearly later and nearly earlier. -/
def edge (O : Loose C) : Submodule ℝ (ι → ℝ) where
  carrier := {x | x ∈ closure C ∧ -x ∈ closure C}
  zero_mem' := by
    obtain ⟨p, hp⟩ := O.room
    have : (0 : ι → ℝ) ∈ closure C := subset_closure (by
      have := O.scale 0 le_rfl p (interior_subset hp); rwa [zero_smul] at this)
    exact ⟨this, by rwa [neg_zero]⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    have add : ∀ x ∈ closure C, ∀ y ∈ closure C, x + y ∈ closure C := fun x hx y hy =>
      map_mem_closure₂ continuous_add hx hy O.add
    exact ⟨add _ hx _ hy, by rw [neg_add]; exact add _ hx' _ hy'⟩
  smul_mem' := by
    rintro r x ⟨hx, hx'⟩
    have mul : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ closure C, r • x ∈ closure C := fun r hr x hx =>
      map_mem_closure (continuous_const_smul r) hx (O.scale r hr)
    rcases le_total 0 r with h | h
    · exact ⟨mul r h _ hx, by rw [← smul_neg]; exact mul r h _ hx'⟩
    · have h' : 0 ≤ -r := neg_nonneg.mpr h
      exact ⟨by have := mul _ h' _ hx'; rwa [neg_smul_neg] at this,
        by have := mul _ h' _ hx; rwa [neg_smul] at this⟩

omit [Fintype ι] [DecidableEq ι] in
theorem edge_mem (O : Loose C) (x : ι → ℝ) : x ∈ edge O ↔ x ∈ closure C ∧ -x ∈ closure C := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Not every difference is on the edge. -/
theorem edge_proper [Nonempty ι] (O : Loose C) : edge O ≠ ⊤ := by
  intro h
  have all : closure C = univ := eq_univ_of_forall fun x => ((edge_mem O x).mp (h ▸ Submodule.mem_top)).1
  have e := O.convex.interior_closure_eq_interior_of_nonempty_interior O.room
  rw [all, interior_univ] at e
  have mem : ∀ x, x ∈ C := fun x => interior_subset (e ▸ mem_univ x)
  have := O.noloop (fun _ => 1) (mem _) (mem _)
  exact one_ne_zero (congrFun this (Classical.arbitrary ι))

omit [Fintype ι] [DecidableEq ι] in
/-- If nothing but zero is on the edge, the order with its limits is an
    order. -/
theorem Loose.order (O : Loose C) (h : edge O = ⊥) : Order (closure C) where
  closed := isClosed_closure
  add _ hx _ hy := map_mem_closure₂ continuous_add hx hy O.add
  scale r hr _ hx := map_mem_closure (continuous_const_smul r) hx (O.scale r hr)
  noloop x hx hx' := (Submodule.mem_bot ℝ).mp (h ▸ (edge_mem O x).mpr ⟨hx, hx'⟩)
  room := O.room.mono (interior_mono subset_closure)

omit [DecidableEq ι] in
/-- A motion that keeps the order keeps it with its limits. -/
theorem near {A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (K : Keeps A C) : Keeps A (closure C) := by
  obtain ⟨T, T0, Td, -, -, TC⟩ := K.flow
  intro c hc start s
  have h : ∀ s, c s - T s (c 0) = 0 := fun s =>
    lasting A (c := fun s => c s - T s (c 0)) (r := 0) (fun s => by
      have := (hc s).sub (Td (c 0) s)
      rwa [← map_sub] at this) (by simp [T0]) s
  rw [sub_eq_zero.mp (h s)]
  exact map_mem_closure (T s).continuous start (TC s)

omit [DecidableEq ι] in
/-- It keeps the edge. -/
theorem edge_kept (O : Loose C) {A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} (K : Keeps A C) {x : ι → ℝ} (hx : x ∈ edge O) :
    A x ∈ edge O := by
  obtain ⟨T, T0, Td, -, -, TC⟩ := (near K).flow
  have mem : ∀ s, T s x ∈ edge O := fun s => (edge_mem O _).mpr
    ⟨TC s x hx.1, by rw [← map_neg]; exact TC s _ hx.2⟩
  have d := hasDerivAt_iff_tendsto_slope.mp (Td x 0)
  rw [T0] at d
  refine (Submodule.closed_of_finiteDimensional (edge O)).mem_of_tendsto d (Filter.Eventually.of_forall fun s => ?_)
  rw [slope_def_module]
  exact (edge O).smul_mem _ ((edge O).sub_mem (mem s) (mem 0))

/-! ## The pattern -/

variable {G : Type*} [AddCommGroup G] [Module ℝ G] {m : ℕ}
  {b : G →ₗ[ℝ] G →ₗ[ℝ] G} {see : G →ₗ[ℝ] (Fin (m + 1) → ℝ)} {C : Set (Fin (m + 1) → ℝ)}

/-- The assumptions of `Arise.Ordered` without the condition on limits. -/
structure Weak (b : G →ₗ[ℝ] G →ₗ[ℝ] G) (see : G →ₗ[ℝ] (Fin (m + 1) → ℝ)) (C : Set (Fin (m + 1) → ℝ)) :
    Prop where
  laws : Table.Laws b
  onto : Function.Surjective see
  closed : ∀ h k, see h = 0 → see k = 0 → see (b h k) = 0
  hidden : ∀ h, see h = 0 → (∀ x, see (b h x) = 0) → h = 0
  loose : Loose C
  kept : ∀ h, see h = 0 → ∀ A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ),
    (∀ x, A (see x) = see (b h x)) → Keeps A C
  pure : ∀ h, see h = 0 → ¬ ∀ x, see (b h x) = see x

/-- **The interactions are one whole**: idle constraints do not mix some of
    them only among themselves. -/
def Whole (b : G →ₗ[ℝ] G →ₗ[ℝ] G) (see : G →ₗ[ℝ] (Fin (m + 1) → ℝ)) : Prop :=
  ∀ L : Submodule ℝ (Fin (m + 1) → ℝ), (∀ h, see h = 0 → ∀ x, see x ∈ L → see (b h x) ∈ L) → L = ⊥ ∨ L = ⊤

/-- An idle constraint moves the differences. -/
theorem Weak.motion (W : Weak b see C) {h : G} (hh : see h = 0) :
    ∃ A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ), ∀ x, A (see x) = see (b h x) := by
  obtain ⟨σ, hσ⟩ := see.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr W.onto)
  have hσ : ∀ v, see (σ v) = v := fun v => LinearMap.congr_fun hσ v
  refine ⟨see ∘ₗ b h ∘ₗ σ, fun x => ?_⟩
  have := W.closed h (σ (see x) - x) hh (by rw [map_sub, hσ, sub_self])
  rw [map_sub, map_sub, sub_eq_zero] at this
  exact this

theorem Weak.ordered (W : Weak b see C) (O : Order (closure C)) : Ordered b see (closure C) :=
  ⟨W.laws, W.onto, W.closed, W.hidden, O, fun h hh A hA => near (W.kept h hh A hA), W.pure⟩

/-- If the interactions are one whole, limits of later differences are an
    order. -/
theorem Weak.limits (W : Weak b see C) (whole : Whole b see) : Ordered b see (closure C) := by
  refine W.ordered (W.loose.order ?_)
  refine (whole (edge W.loose) fun h hh x hx => ?_).resolve_right (edge_proper W.loose)
  obtain ⟨A, hA⟩ := W.motion hh
  rw [← hA]
  exact edge_kept W.loose (W.kept h hh A hA) hx

/-- The moves of relativity mix all differences. -/
theorem mixes (two : 2 ≤ m) (L : Submodule ℝ (Fin (m + 1) → ℝ))
    (h : ∀ i j, ∀ v ∈ L, rot i j v ∈ L) : L = ⊥ ∨ L = ⊤ := by
  refine or_iff_not_imp_left.mpr fun ne => ?_
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff L).mp ne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp v0
  have hj : v j ≠ 0 := hj
  have sg : ∀ i, Light.sign m i ≠ 0 := fun i e => by
    have := sign_unit i
    rw [e, zero_mul] at this; exact zero_ne_one this
  have other : ∀ k, k ≠ j → (Pi.single k 1 : Fin (m + 1) → ℝ) ∈ L := fun k kj => by
    obtain ⟨i, hi⟩ := Table.fresh ({k, j} : Finset (Fin (m + 1)))
      (by rw [Fintype.card_fin]; exact lt_of_le_of_lt Finset.card_le_two (by omega))
    have ik : i ≠ k := fun e => hi (by simp [e])
    have ij : i ≠ j := fun e => hi (by simp [e])
    have h1 := h k i _ (h i j v hv)
    have e : rot k i (rot i j v) = (Light.sign m i * (Light.sign m j * v j)) • (Pi.single k 1 : Fin (m + 1) → ℝ) := by
      funext r
      simp only [rot_apply, Table.turn, Table.δ, Pi.smul_apply, smul_eq_mul, Pi.single_apply, if_true, if_neg ij,
        if_neg ik.symm, if_neg kj]
      ring
    rw [e] at h1
    exact (L.smul_mem_iff (mul_ne_zero (sg i) (mul_ne_zero (sg j) hj))).mp h1
  have all : ∀ k, (Pi.single k 1 : Fin (m + 1) → ℝ) ∈ L := fun k => by
    by_cases kj : k = j
    · subst kj
      obtain ⟨i, hi⟩ := Table.fresh ({k} : Finset (Fin (m + 1)))
        (by rw [Fintype.card_fin, Finset.card_singleton]; omega)
      have ik : i ≠ k := fun e => hi (by simp [e])
      have h1 := h k i _ (other i ik)
      have e : rot k i (Pi.single i 1) = Light.sign m i • (Pi.single k 1 : Fin (m + 1) → ℝ) := by
        funext r
        simp only [rot_apply, Table.turn, Table.δ, Pi.smul_apply, smul_eq_mul, Pi.single_apply, if_true,
          if_neg ik.symm]
        ring
      rw [e] at h1
      exact (L.smul_mem_iff (sg i)).mp h1
    · exact other k kj
  refine (Submodule.eq_top_iff').mpr fun x => ?_
  have : x = ∑ k, x k • (Pi.single k 1 : Fin (m + 1) → ℝ) := by
    funext r; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun k _ => L.smul_mem _ (all k)

/-- With as many idle constraints as an order allows, a closed order makes
    the interactions one whole. -/
theorem whole_of (three : 3 ≤ m) (W : Ordered b see C)
    (many : (m + 1) * m ≤ 2 * Module.finrank ℝ (LinearMap.ker see)) : Whole b see := by
  obtain ⟨Q, l, -, P⟩ := W.coordinates three many
  intro L hL
  have idle : ∀ i j, see (l i j) = 0 := fun i j => Q.symm.map_eq_zero_iff.mp (P.idle i j)
  have back : ∀ i j, ∀ v ∈ L.comap Q.toLinearMap, rot i j v ∈ L.comap Q.toLinearMap := fun i j v hv => by
    obtain ⟨x, hx⟩ := W.onto (Q v)
    have h1 := hL (l i j) (idle i j) x (by rw [hx]; exact hv)
    have h2 := P.turns i j x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hx, Q.symm_apply_apply] at h2
    show Q (rot i j v) ∈ L
    rw [rot_apply, ← h2, Q.apply_symm_apply]
    exact h1
  rcases mixes (by omega) _ back with h | h
  · left
    refine (Submodule.eq_bot_iff L).mpr fun x hx => ?_
    have : Q.symm x ∈ L.comap Q.toLinearMap := by
      show Q (Q.symm x) ∈ L
      rwa [Q.apply_symm_apply]
    rw [h] at this
    exact Q.symm.map_eq_zero_iff.mp ((Submodule.mem_bot ℝ).mp this)
  · right
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    have : Q.symm x ∈ L.comap Q.toLinearMap := h ▸ Submodule.mem_top
    have h1 : Q (Q.symm x) ∈ L := this
    rwa [Q.apply_symm_apply] at h1

/-- **What decides whether there is a largest speed.** Let idle constraints
    respect a notion of later, with at least n(n-1)/2 of them for n ≥ 4
    independent interactions. In suitable coordinates later means a light
    cone, up to its boundary, exactly when the interactions are one whole. -/
theorem finite_iff (three : 3 ≤ m) (W : Weak b see C)
    (many : (m + 1) * m ≤ 2 * Module.finrank ℝ (LinearMap.ker see)) :
    Whole b see ↔ ∃ Q : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ),
      (∀ v, Q v ∈ C → 0 ≤ v 0 ∧ ∑ i : Fin m, v i.succ ^ 2 ≤ v 0 ^ 2) ∧
        ∀ v, 0 < v 0 → ∑ i : Fin m, v i.succ ^ 2 < v 0 ^ 2 → Q v ∈ C := by
  constructor
  · intro whole
    obtain ⟨Q, l, hC, -⟩ := (W.limits whole).coordinates three many
    refine ⟨Q, fun v hv => ?_, fun v v0 hv => ?_⟩
    · have : v ∈ Q ⁻¹' closure C := subset_closure hv
      rwa [hC] at this
    · have cont : Continuous Q := (LinearMap.toContinuousLinearMap Q.toLinearMap).continuous
      have cont' : Continuous Q.symm := (LinearMap.toContinuousLinearMap Q.symm.toLinearMap).continuous
      let U : Set (Fin (m + 1) → ℝ) := {v | 0 < v 0 ∧ ∑ i : Fin m, v i.succ ^ 2 < v 0 ^ 2}
      have hU : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_finset_sum _ fun (i : Fin m) _ => (continuous_apply i.succ).pow 2)
          ((continuous_apply 0).pow 2))
      have sub : Q.symm ⁻¹' U ⊆ closure C := fun x hx => by
        have : Q.symm x ∈ cone m := ⟨hx.1.le, hx.2.le⟩
        rw [← hC] at this
        have h : Q (Q.symm x) ∈ closure C := this
        rwa [Q.apply_symm_apply] at h
      have h1 : Q v ∈ interior (closure C) := interior_maximal sub (hU.preimage cont')
        (show Q.symm (Q v) ∈ U by rw [Q.symm_apply_apply]; exact ⟨v0, hv⟩)
      rw [W.loose.convex.interior_closure_eq_interior_of_nonempty_interior W.loose.room] at h1
      exact interior_subset h1
  · rintro ⟨Q, inside, -⟩
    refine whole_of three (W.ordered (W.loose.order ?_)) many
    have cont' : Continuous Q.symm := (LinearMap.toContinuousLinearMap Q.symm.toLinearMap).continuous
    have sub : closure C ⊆ Q.symm ⁻¹' cone m := closure_minimal
      (fun x hx => inside _ (by rwa [Q.apply_symm_apply])) ((cone_order m).closed.preimage cont')
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    refine Q.symm.map_eq_zero_iff.mp ((cone_order m).noloop _ (sub hx.1) ?_)
    rw [← map_neg]; exact sub hx.2

/-! ## The case without a largest speed -/

/-- The rotations and changes of velocity of Newton's mechanics: motions that
    do not change times and that rotate the differences at equal times. -/
def Slow (m : ℕ) : Submodule ℝ ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) where
  carrier := {A | (∀ v, A v 0 = 0) ∧ ∀ x y, x 0 = 0 → y 0 = 0 → form x (A y) + form y (A x) = 0}
  zero_mem' := ⟨fun _ => rfl, fun x y _ _ => by simp⟩
  add_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨fun v => by simp [hA, hB], fun x y hx hy => ?_⟩
    simp only [LinearMap.add_apply, map_add]
    linarith [hA' x y hx hy, hB' x y hx hy]
  smul_mem' := by
    rintro r A ⟨hA, hA'⟩
    refine ⟨fun v => by simp [hA], fun x y hx hy => ?_⟩
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    linear_combination r * hA' x y hx hy

def Slow.comm (h k : Slow m) : Slow m :=
  ⟨h.1 ∘ₗ k.1 - k.1 ∘ₗ h.1, fun v => by simp [h.2.1, k.2.1], fun x y hx hy => by
    have e : ∀ h k : Slow m, form x (h.1 (k.1 y)) = form y (k.1 (h.1 x)) := fun h k => by
      have h1 := h.2.2 x (k.1 y) hx (k.2.1 y)
      have h2 := k.2.2 y (h.1 x) hy (h.2.1 x)
      rw [form_symm (h.1 x)] at h2
      linarith
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    rw [e h k, e k h]; ring⟩

/-- Shifts in time and space, rotations and changes of velocity. -/
abbrev Drifts (m : ℕ) := (Fin (m + 1) → ℝ) × Slow m

/-- Their commutators in Newton's mechanics. -/
def drift : Drifts m →ₗ[ℝ] Drifts m →ₗ[ℝ] Drifts m :=
  LinearMap.mk₂ ℝ (fun x y => (x.2.1 y.1 - y.2.1 x.1, Slow.comm x.2 y.2))
    (fun x x' y => Prod.ext (by simp; abel) (Subtype.ext <| by
      simp only [Slow.comm, Prod.snd_add, Submodule.coe_add, LinearMap.add_comp, LinearMap.comp_add]; abel))
    (fun c x y => Prod.ext (by simp [smul_sub]) (Subtype.ext <| by
      simp only [Slow.comm, Prod.smul_snd, Submodule.coe_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]))
    (fun x y y' => Prod.ext (by simp; abel) (Subtype.ext <| by
      simp only [Slow.comm, Prod.snd_add, Submodule.coe_add, LinearMap.add_comp, LinearMap.comp_add]; abel))
    (fun c x y => Prod.ext (by simp [smul_sub]) (Subtype.ext <| by
      simp only [Slow.comm, Prod.smul_snd, Submodule.coe_smul, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]))

theorem drift_fst (x y : Drifts m) : (drift x y).1 = x.2.1 y.1 - y.2.1 x.1 := rfl
theorem drift_snd (x y : Drifts m) (v : Fin (m + 1) → ℝ) :
    (drift x y).2.1 v = x.2.1 (y.2.1 v) - y.2.1 (x.2.1 v) := rfl

theorem fewer {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (S T : Submodule ℝ V)
    (f : V →ₗ[ℝ] V) (into : ∀ x ∈ S, f x ∈ T) (zero : ∀ x ∈ S, f x = 0 → x = 0) :
    Module.finrank ℝ S ≤ Module.finrank ℝ T := by
  refine LinearMap.finrank_le_finrank_of_injective (f := f.restrict into) fun x y h => ?_
  have h1 : f (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
  exact Subtype.ext (sub_eq_zero.mp (zero _ (S.sub_mem x.2 y.2) h1))

/-- There are as many as in relativity. -/
theorem slow_many (m : ℕ) : (m + 1) * m ≤ 2 * Module.finrank ℝ (Slow m) := by
  let still : ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) →ₗ[ℝ] ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) :=
    { toFun := fun A => A - (LinearMap.proj 0 ∘ₗ A).smulRight (Pi.single 0 1)
      map_add' := fun A B => LinearMap.ext fun v => by simp [add_smul]; abel
      map_smul' := fun c A => LinearMap.ext fun v => by simp [smul_sub, mul_smul] }
  have e : ∀ A v, still A v = A v - A v 0 • (Pi.single 0 1 : Fin (m + 1) → ℝ) := fun A v => rfl
  have into : ∀ A ∈ Skew m, still A ∈ Slow m := fun A hA => by
    refine ⟨fun v => by simp [e], fun x y hx hy => ?_⟩
    have z : ∀ x : Fin (m + 1) → ℝ, x 0 = 0 → form x (Pi.single 0 1) = 0 := fun x hx => by
      rw [form_symm, form_single, hx, mul_zero]
    simp only [e, map_sub, map_smul, z x hx, z y hy, smul_zero, sub_zero]
    exact hA x y
  have zero : ∀ A ∈ Skew m, still A = 0 → A = 0 := fun A kA hA => LinearMap.ext fun v => by
    have h : ∀ v, A v = A v 0 • (Pi.single 0 1 : Fin (m + 1) → ℝ) := fun v =>
      sub_eq_zero.mp (LinearMap.congr_fun hA v)
    have g : ∀ v, v 0 ≠ 0 → A v = 0 := fun v hv => by
      have h1 := kA v v
      rw [h v, map_smul, form_symm, form_single, smul_eq_mul] at h1
      have : Light.sign m 0 = 1 := rfl
      rw [this, one_mul] at h1
      have : A v 0 * v 0 = 0 := by linarith
      rw [h v, (mul_eq_zero.mp this).resolve_right hv, zero_smul]
    by_cases hv : v 0 = 0
    · have h1 := g (v + Pi.single 0 1) (by simp [hv])
      rwa [map_add, g (Pi.single 0 1) (by simp), add_zero] at h1
    · exact g v hv
  exact (turns m).trans (Nat.mul_le_mul_left 2 (fewer _ _ still into zero))

/-- Later at any distance. -/
def after (m : ℕ) : Set (Fin (m + 1) → ℝ) := {v | 0 < v 0 ∨ v = 0}

/-- **Newton's mechanics meets every assumption but one.** It has as many
    idle constraints, and they respect an order without a largest speed. But
    its interactions are not one whole: the idle constraints mix the shifts
    in space only among themselves. -/
theorem newton (one : 1 ≤ m) : Weak (G := Drifts m) drift (LinearMap.fst ℝ _ _) (after m) ∧
    (m + 1) * m ≤ 2 * Module.finrank ℝ (LinearMap.ker (LinearMap.fst ℝ (Fin (m + 1) → ℝ) (Slow m))) ∧
    ¬ Whole (G := Drifts m) drift (LinearMap.fst ℝ _ _) := by
  have turn : ∀ h : Drifts m, h.1 = 0 → ∀ x, (drift h x).1 = h.2.1 x.1 := fun h hh x => by
    rw [drift_fst, hh, map_zero, sub_zero]
  refine ⟨⟨⟨fun x => ?_, fun x y z => ?_⟩, fun v => ⟨(v, 0), rfl⟩, fun h k hh hk => ?_, fun h hh al => ?_,
      ⟨?_, ?_, ?_, ?_⟩, fun h hh A hA => ?_, fun h hh al => ?_⟩, ?_, fun whole => ?_⟩
  · exact Prod.ext (sub_self _) (Subtype.ext (LinearMap.ext fun v => sub_self _))
  · refine Prod.ext ?_ (Subtype.ext (LinearMap.ext fun v => ?_))
    · simp only [Prod.fst_add, drift_fst, drift_snd, map_sub]; abel
    · simp only [Prod.snd_add, Submodule.coe_add, LinearMap.add_apply, drift_snd, map_sub]; abel
  · have hh : h.1 = 0 := hh
    have hk : k.1 = 0 := hk
    show (drift h k).1 = 0
    rw [turn h hh, hk, map_zero]
  · have hh : h.1 = 0 := hh
    refine Prod.ext hh (Subtype.ext <| LinearMap.ext fun v => ?_)
    exact (turn h hh (v, 0)).symm.trans (al (v, 0))
  · rintro x (hx | rfl) y (hy | rfl)
    · exact Or.inl (add_pos hx hy)
    · rw [add_zero]; exact Or.inl hx
    · rw [zero_add]; exact Or.inl hy
    · rw [add_zero]; exact Or.inr rfl
  · rintro r hr x (hx | rfl)
    · rcases hr.eq_or_lt with rfl | hr
      · exact Or.inr (zero_smul _ _)
      · exact Or.inl (mul_pos hr hx)
    · exact Or.inr (smul_zero _)
  · rintro x (hx | rfl) hx'
    · rcases hx' with h | h
      · exact absurd h (by simpa using hx.le)
      · exact neg_eq_zero.mp h
    · rfl
  · refine ⟨Pi.single 0 1, interior_maximal (t := {v : Fin (m + 1) → ℝ | 0 < v 0}) (fun v hv => Or.inl hv)
      (isOpen_lt continuous_const (continuous_apply 0)) ?_⟩
    simp
  · have hh : h.1 = 0 := hh
    have : A = h.2.1 := LinearMap.ext fun v => (hA (v, 0)).trans (turn h hh (v, 0))
    subst this
    intro c hc start s
    have d : ∀ t, HasDerivAt (fun s => c s 0) 0 t := fun t => (coord (hc t) 0).congr_deriv (h.2.2.1 _)
    have const : c s 0 = c 0 0 :=
      is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s 0
    rcases start with h0 | h0
    · exact Or.inl (by rw [const]; exact h0)
    · exact Or.inr (lasting h.2.1 hc h0 s)
  · have hh : h.1 = 0 := hh
    have e : h.2.1 (Pi.single 0 1) = Pi.single 0 1 :=
      (turn h hh (Pi.single 0 1, 0)).symm.trans (al (Pi.single 0 1, 0))
    have := h.2.2.1 (Pi.single 0 1)
    rw [e] at this
    simp at this
  · rw [LinearMap.ker_fst, LinearMap.finrank_range_of_inj LinearMap.inr_injective]
    exact slow_many m
  · rcases whole (LinearMap.ker (LinearMap.proj 0)) fun h hh x hx => by
        show (drift h x).1 0 = 0
        rw [turn h hh]; exact h.2.2.1 _ with e | e
    · have : (Pi.single ⟨1, by omega⟩ 1 : Fin (m + 1) → ℝ) ∈
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0) := by
        show (Pi.single ⟨1, by omega⟩ 1 : Fin (m + 1) → ℝ) 0 = 0
        exact Pi.single_eq_of_ne (by simp [Fin.ext_iff]) _
      rw [e] at this
      have := congrFun ((Submodule.mem_bot ℝ).mp this) ⟨1, by omega⟩
      simp at this
    · have : (Pi.single 0 1 : Fin (m + 1) → ℝ) ∈ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0) :=
        e ▸ Submodule.mem_top
      have : (Pi.single 0 1 : Fin (m + 1) → ℝ) 0 = 0 := this
      simp at this

#print axioms edge_proper
#print axioms edge_kept
#print axioms Weak.limits
#print axioms mixes
#print axioms whole_of
#print axioms finite_iff
#print axioms slow_many
#print axioms newton
end Speed
