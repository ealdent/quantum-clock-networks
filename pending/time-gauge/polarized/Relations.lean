import Reorder
import Mathlib.LinearAlgebra.Quotient.Basic

/- The theory itself. States that overlap with nothing are left out, and the operators act on what remains. There the letters can be exchanged by the rule of the paper, the two off-diagonal entries agree on the empty state, and the determinant of the matrix is one. -/
namespace Relations
open Swaps Weave Entries Reorder

theorem dist_ne (y z : Right) : y.1 + z.1 + 1 ≠ 0 := fun h => by
  have := sum_re y z
  rw [eq_neg_of_add_eq_zero_left h] at this
  norm_num at this

theorem square_ne (y z : Right) : (y.1 + z.1) ^ 2 - 1 ≠ 0 := by
  have : (y.1 + z.1) ^ 2 - 1 = (y.1 + z.1 - 1) * (y.1 + z.1 + 1) := by ring
  rw [this]
  exact mul_ne_zero (sum_ne' y z) (dist_ne y z)

/-- The states that overlap with nothing. -/
def voids : Submodule ℂ Acts where
  carrier := {x | Void x}
  add_mem' := Void.add
  zero_mem' := Void.zero
  smul_mem' k _ h := Void.smul h k

/-- On the empty state the two off-diagonal entries agree. -/
theorem off_void (z : Right) : Void (put ((z, true), false) bare - put ((z, false), true) bare) := by
  refine void_of (Submodule.span ℂ {put ((z, true), false) bare - put ((z, false), true) bare}) (fun x hx => ?_) (fun x hx a b y => ?_) (Submodule.mem_span_singleton_self _)
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [close_put]
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, map_sub, wipe_put, wipe_put]
    refine Submodule.smul_mem _ _ (Submodule.mem_span_singleton.mpr ?_)
    have ne := square_ne y z
    cases a <;> cases b
    · refine ⟨1, ?_⟩
      simp
      match_scalars <;> field_simp <;> ring
    · refine ⟨0, ?_⟩
      simp
      module
    · refine ⟨0, ?_⟩
      simp
      module
    · refine ⟨1, ?_⟩
      simp
      match_scalars <;> field_simp <;> ring

/-- The point one step farther. -/
def up (z : Right) : Right := ⟨z.1 + 1, by rw [Complex.add_re, Complex.one_re]; linarith [z.2]⟩

/-- The determinant acts on a state, less the state. -/
noncomputable def excess (z : Right) (s : Acts) : Acts := put ((up z, false), false) (put ((z, true), true) s) - put ((up z, false), true) (put ((z, true), false) s) - s

/-- States that vanish because of the order of the letters. -/
noncomputable def pairing (z : Right) (a c : Bool) (s : Acts) : Acts := put ((up z, a), false) (put ((z, c), true) s) + put ((up z, c), false) (put ((z, a), true) s) - put ((up z, a), true) (put ((z, c), false) s) - put ((up z, c), true) (put ((z, a), false) s)

theorem pairing_void (z : Right) (a c : Bool) (s : Acts) : Void (pairing z a c s) := by
  have e : pairing z a c s = differ (up z) z a false c true s + (-1 : ℂ) • differ (up z) z a true c false s := by
    have : (up z).1 - z.1 = 1 := by simp [up]
    simp only [pairing, differ, this]
    module
  rw [e]
  exact (differ_void _ _ _ _ _ _ _).add ((differ_void _ _ _ _ _ _ _).smul _)

theorem wipe_excess (e f : Bool) (y z : Right) (s : Acts) : wipe e f y.1 (excess z s) = excess z (wipe e f y.1 s) +
    if e then (1 / ((y.1 + z.1 - 1) * (y.1 + z.1 + 1))) • pairing z false true (wipe true f y.1 s) + (1 / (2 * (y.1 + z.1 + 1))) • pairing z true true (wipe false f y.1 s) else (1 / (2 * (y.1 + z.1 - 1))) • pairing z false false (wipe true f y.1 s) := by
  have n0 := sum_ne y z
  have n1 := sum_ne' y z
  have n2 := dist_ne y z
  have n3 : y.1 + z.1 + 2 ≠ 0 := fun h => by
    have := sum_re y z
    rw [eq_neg_of_add_eq_zero_left h] at this
    norm_num at this
  have k1 : ((y.1 + z.1) ^ 2 - 1)⁻¹ = 1 / ((y.1 + z.1 - 1) * (y.1 + z.1 + 1)) := (congrArg Inv.inv (by ring)).trans (inv_eq_one_div _)
  have k2 : ((y.1 + z.1 + 1) ^ 2 - 1)⁻¹ = 1 / ((y.1 + z.1) * (y.1 + z.1 + 2)) := (congrArg Inv.inv (by ring)).trans (inv_eq_one_div _)
  have k3 : y.1 + (up z).1 = y.1 + z.1 + 1 := by simp only [up]; ring
  cases e <;> cases f
  all_goals
    simp only [excess, pairing, map_sub, wipe_put, k1, k2, k3, Fintype.sum_bool, map_add, map_smul, map_zero, if_true, if_false, reduceCtorEq]
    match_scalars <;> field_simp <;> ring

/-- **The determinant is one.** -/
theorem excess_void (z : Right) (s : Acts) : Void (excess z s) := by
  refine void_of (Submodule.span ℂ (Set.range (excess z)) ⊔ voids) (fun u hu => ?_) (fun u hu e f y => ?_) (Submodule.mem_sup_left (Submodule.subset_span ⟨s, rfl⟩))
  · obtain ⟨u₁, h₁, v, hv, rfl⟩ := Submodule.mem_sup.mp hu
    clear hu
    have : close v = 0 := by rw [← meet_bare]; exact hv bare
    rw [map_add, this, add_zero]
    induction h₁ using Submodule.span_induction with
    | mem u h =>
      obtain ⟨s, rfl⟩ := h
      simp [excess, close_put]
    | zero => simp
    | add u u' _ _ h h' => rw [map_add, h, h', add_zero]
    | smul k u _ h => rw [map_smul, h, smul_zero]
  · obtain ⟨u₁, h₁, v, hv, rfl⟩ := Submodule.mem_sup.mp hu
    clear hu
    rw [map_add]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (Void.wipe hv e f y))
    induction h₁ using Submodule.span_induction with
    | mem u h =>
      obtain ⟨s, rfl⟩ := h
      rw [wipe_excess]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.mem_sup_right ?_)
      cases e
      · exact (pairing_void _ _ _ _).smul _
      · exact ((pairing_void _ _ _ _).smul _).add ((pairing_void _ _ _ _).smul _)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u u' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | smul k u _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- The states of the theory. -/
abbrev State := Acts ⧸ voids

/-- The state that a combination of scripts stands for. -/
noncomputable def state : Acts →ₗ[ℂ] State := voids.mkQ

/-- The empty state. -/
noncomputable def vac : State := state bare

/-- The entry `T^{ab}(z)` as an operator. -/
noncomputable def entry (a b : Bool) (z : Right) : State →ₗ[ℂ] State := voids.mapQ voids (put ((z, a), b)) fun _ h => Void.put h _

/-- The operator that takes a letter away. -/
noncomputable def lower (a b : Bool) (y : Right) : State →ₗ[ℂ] State := voids.mapQ voids (wipe a b y.1) fun _ h => Void.wipe h a b y

theorem entry_state (a b : Bool) (z : Right) (s : Acts) : entry a b z (state s) = state (put ((z, a), b) s) := rfl

theorem lower_state (a b : Bool) (y : Right) (s : Acts) : lower a b y (state s) = state (wipe a b y.1 s) := rfl

theorem state_eq {s t : Acts} : state s = state t ↔ Void (s - t) := Submodule.Quotient.eq voids

theorem state_surjective : Function.Surjective state := Submodule.mkQ_surjective _

/-- The exchange rule for operators. -/
theorem exchange (a b c d : Bool) (y z : Right) (q : State) : lower a b y (entry c d z q) = ((y.1 + z.1) ^ 2 - 1)⁻¹ • (((y.1 + z.1) * (y.1 + z.1 - 1)) • entry c d z (lower a b y q) + (y.1 + z.1) • entry a d z (lower c b y q)
    + if b = d then ∑ m, ((y.1 + z.1 - 1) • entry c m z (lower a m y q) + entry a m z (lower c m y q)) else 0) := by
  obtain ⟨s, rfl⟩ := state_surjective q
  simp only [entry_state, lower_state, wipe_put, map_smul, map_add]
  split_ifs <;> simp only [map_sum, map_add, map_smul, map_zero]

theorem lower_vac (a b : Bool) (y : Right) : lower a b y vac = if a = b then vac else 0 := by
  rw [vac, lower_state, wipe_bare]
  split_ifs
  · rfl
  · exact map_zero _

/-- The rule for exchanging two letters. -/
theorem order (z x : Right) (a b c d : Bool) (q : State) : (z.1 - x.1) • entry a b z (entry c d x q) + entry c b z (entry a d x q) = (z.1 - x.1) • entry c d x (entry a b z q) + entry c b x (entry a d z q) := by
  obtain ⟨s, rfl⟩ := state_surjective q
  have k := state_eq.mpr (differ_void z x a b c d s)
  simp only [map_add, map_smul] at k
  exact k

/-- The two off-diagonal entries agree on the empty state. -/
theorem off (z : Right) : entry true false z vac = entry false true z vac := state_eq.mpr (off_void z)

/-- The determinant of the matrix is one. -/
theorem determinant (z : Right) (q : State) : entry false false (up z) (entry true true z q) - entry false true (up z) (entry true false z q) = q := by
  obtain ⟨s, rfl⟩ := state_surjective q
  simp only [entry_state, ← map_sub]
  exact state_eq.mpr (excess_void z s)

/-- The overlap of two states of the theory. -/
noncomputable def product : State →ₗ[ℂ] State →ₗ[ℂ] ℂ :=
  (voids.liftQ (voids.liftQ meet fun s hs => LinearMap.ext fun t => by rw [meet_comm]; exact hs t).flip fun t ht => LinearMap.ext fun q => by
    obtain ⟨s, rfl⟩ := state_surjective q
    exact ht s).flip

theorem product_state (s t : Acts) : product (state s) (state t) = meet s t := rfl

theorem product_comm (q r : State) : product q r = product r q := by
  obtain ⟨s, rfl⟩ := state_surjective q
  obtain ⟨t, rfl⟩ := state_surjective r
  exact meet_comm s t

theorem product_entry (a b : Bool) (z : Right) (q r : State) : product (entry a b z q) r = product q (lower a b z r) := by
  obtain ⟨s, rfl⟩ := state_surjective q
  obtain ⟨t, rfl⟩ := state_surjective r
  exact meet_put z a b s t

theorem product_vac (s : Acts) : product vac (state s) = close s := meet_bare s

#print axioms dist_ne
#print axioms square_ne
#print axioms off_void
#print axioms pairing_void
#print axioms wipe_excess
#print axioms excess_void
#print axioms entry_state
#print axioms lower_state
#print axioms state_eq
#print axioms state_surjective
#print axioms exchange
#print axioms lower_vac
#print axioms order
#print axioms off
#print axioms determinant
#print axioms product_state
#print axioms product_comm
#print axioms product_entry
#print axioms product_vac
end Relations
