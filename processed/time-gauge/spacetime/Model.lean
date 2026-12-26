import Arise
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- The patterns exist, for every curvature. -/
namespace Model
open Set Later Round Light Arise

variable {m : ℕ}

/-- The light cone is an order. -/
theorem cone_order (m : ℕ) : Order (cone m) where
  closed := by
    have h1 : IsClosed {x : Fin (m + 1) → ℝ | 0 ≤ x 0} := isClosed_le continuous_const (continuous_apply 0)
    have h2 : IsClosed {x : Fin (m + 1) → ℝ | ∑ i : Fin m, x i.succ ^ 2 ≤ x 0 ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter h2
  add x hx y hy := by
    refine ⟨add_nonneg hx.1 hy.1, ?_⟩
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin m => x i.succ) fun i => y i.succ
    have h1 : (∑ i : Fin m, x i.succ * y i.succ) ^ 2 ≤ (x 0 * y 0) ^ 2 := by
      rw [mul_pow]
      exact cs.trans (mul_le_mul hx.2 hy.2 (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))
    have h2 := (abs_le_of_sq_le_sq' h1 (mul_nonneg hx.1 hy.1)).2
    have e : ∑ i : Fin m, (x + y) i.succ ^ 2 = ∑ i : Fin m, x i.succ ^ 2 + ∑ i : Fin m, y i.succ ^ 2 +
        2 * ∑ i : Fin m, x i.succ * y i.succ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
    rw [e, Pi.add_apply]
    linarith [hx.2, hy.2, add_sq (x 0) (y 0)]
  scale r hr x hx := by
    refine ⟨mul_nonneg hr hx.1, ?_⟩
    have e : ∑ i : Fin m, (r • x) i.succ ^ 2 = r ^ 2 * ∑ i : Fin m, x i.succ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, Pi.smul_apply, smul_eq_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)
  noloop x hx hx' := by
    have h0 : x 0 = 0 := le_antisymm (by have h : 0 ≤ -x 0 := hx'.1; linarith) hx.1
    have h1 := hx.2
    rw [h0, zero_pow two_ne_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x (Fin.succ i))).mp
      (le_antisymm h1 (Finset.sum_nonneg fun i _ => sq_nonneg _))
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact pow_eq_zero_iff two_ne_zero |>.mp (h2 j (Finset.mem_univ j))
  room := by
    refine ⟨Pi.single 0 1, mem_interior.mpr
      ⟨{x | 0 < x 0} ∩ {x | ∑ i : Fin m, x i.succ ^ 2 < x 0 ^ 2}, fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩,
        (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt (by fun_prop) (by fun_prop)), ?_, ?_⟩⟩
    · show (0 : ℝ) < (Pi.single 0 1 : Fin (m + 1) → ℝ) 0
      simp
    · show ∑ i : Fin m, (Pi.single 0 1 : Fin (m + 1) → ℝ) i.succ ^ 2 < (Pi.single 0 1 : Fin (m + 1) → ℝ) 0 ^ 2
      simp

/-- A motion that keeps the interval keeps the light cone. -/
theorem cone_kept {A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)}
    (skew : ∀ x y, form x (A y) + form y (A x) = 0) : Keeps A (cone m) := by
  intro c hc start s
  have d : ∀ t, HasDerivAt (fun s => form (c s) (c s)) 0 t := fun t => by
    have h : HasDerivAt (fun s => ∑ i, sign m i * c s i * c s i)
        (∑ i, (sign m i * A (c t) i * c t i + sign m i * c t i * A (c t) i)) t :=
      HasDerivAt.fun_sum fun i _ => ((coord (hc t) i).const_mul _).mul (coord (hc t) i)
    rw [Finset.sum_add_distrib] at h
    refine h.congr_deriv ?_
    have := skew (c t) (c t)
    rw [← this]
    congr 1
    exact form_symm (A (c t)) (c t)
  have const := fun t => is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  have pos : ∀ t, 0 ≤ form (c t) (c t) := fun t => by
    have : form (c t) (c t) = form (c 0) (c 0) := const t
    rw [this]; exact ((cone_form _).mp start).2
  refine (cone_form _).mpr ⟨?_, pos s⟩
  by_contra neg
  push_neg at neg
  have cont : Continuous fun t => c t 0 :=
    (continuous_apply 0).comp (continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt)
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge cont ⟨s, neg.le⟩ ⟨0, start.1⟩
  have hr : c r 0 = 0 := hr
  have h1 : c r ∈ cone m := (cone_form _).mpr ⟨hr.ge, pos r⟩
  have h2 : -c r ∈ cone m := (cone_form _).mpr ⟨by rw [Pi.neg_apply, hr, neg_zero], by
    rw [(form (-c r)).map_neg, form.map_neg, LinearMap.neg_apply, neg_neg]; exact pos r⟩
  rw [lasting A hc ((cone_order m).noloop _ h1 h2) s] at neg
  exact lt_irrefl _ neg

/-- The motions that keep the interval. -/
def Skew (m : ℕ) : Submodule ℝ ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) where
  carrier := {A | ∀ x y, form x (A y) + form y (A x) = 0}
  zero_mem' x y := by simp
  add_mem' := by
    intro A B hA hB x y
    simp only [LinearMap.add_apply, map_add]
    linarith [hA x y, hB x y]
  smul_mem' := by
    intro r A hA x y
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    linear_combination r * hA x y

theorem Skew.move (h : Skew m) (x y : Fin (m + 1) → ℝ) : form x (h.1 y) = -form (h.1 x) y := by
  rw [form_symm (h.1 x) y]; linarith [h.2 x y]

/-- Two shifts make a turn. -/
noncomputable def wedge (a c : Fin (m + 1) → ℝ) : Skew m :=
  ⟨(form c).smulRight a - (form a).smulRight c, fun x y => by
    simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, map_smul, smul_eq_mul]
    rw [form_symm x a, form_symm x c, form_symm y a, form_symm y c]; ring⟩

theorem wedge_apply (a c y : Fin (m + 1) → ℝ) : (wedge a c).1 y = form c y • a - form a y • c := rfl

/-- The commutator of two motions. -/
def comm (h k : Skew m) : Skew m :=
  ⟨h.1 ∘ₗ k.1 - k.1 ∘ₗ h.1, fun x y => by
    have e : ∀ h k : Skew m, form x (h.1 (k.1 y)) = form y (k.1 (h.1 x)) := fun h k => by
      rw [Skew.move, Skew.move, neg_neg, form_symm]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    rw [e h k, e k h]; ring⟩

theorem comm_apply (h k : Skew m) (y : Fin (m + 1) → ℝ) : (comm h k).1 y = h.1 (k.1 y) - k.1 (h.1 y) := rfl

/-- The constraints of a spacetime with curvature Λ. The first entry is a
    shift in space and time, the second a rotation or boost. -/
abbrev Moves (m : ℕ) := (Fin (m + 1) → ℝ) × Skew m

/-- Their commutator. -/
noncomputable def table (Λ : ℝ) : Moves m →ₗ[ℝ] Moves m →ₗ[ℝ] Moves m :=
  LinearMap.mk₂ ℝ (fun x y => (x.2.1 y.1 - y.2.1 x.1, comm x.2 y.2 + Λ • wedge x.1 y.1))
    (fun x x' y => Prod.ext (by simp; abel) (Subtype.ext <| LinearMap.ext fun v => by
      simp [comm_apply, wedge_apply]; module))
    (fun c x y => Prod.ext (by simp [smul_sub]) (Subtype.ext <| LinearMap.ext fun v => by
      simp [comm_apply, wedge_apply]; module))
    (fun x y y' => Prod.ext (by simp; abel) (Subtype.ext <| LinearMap.ext fun v => by
      simp [comm_apply, wedge_apply]; module))
    (fun c x y => Prod.ext (by simp [smul_sub]) (Subtype.ext <| LinearMap.ext fun v => by
      simp [comm_apply, wedge_apply]; module))

theorem table_fst (Λ : ℝ) (x y : Moves m) : (table Λ x y).1 = x.2.1 y.1 - y.2.1 x.1 := rfl
theorem table_snd (Λ : ℝ) (x y : Moves m) (v : Fin (m + 1) → ℝ) : (table Λ x y).2.1 v =
    x.2.1 (y.2.1 v) - y.2.1 (x.2.1 v) + Λ • (form y.1 v • x.1 - form x.1 v • y.1) := rfl

/-- The table obeys the laws of commutators. -/
theorem laws (Λ : ℝ) : Table.Laws (K := ℝ) (G := Moves m) (table Λ) where
  self x := by
    refine Prod.ext ?_ (Subtype.ext <| LinearMap.ext fun v => ?_)
    · rw [table_fst, sub_self]; rfl
    · rw [table_snd, sub_self, sub_self, smul_zero, add_zero]; rfl
  jacobi x y z := by
    refine Prod.ext ?_ (Subtype.ext <| LinearMap.ext fun v => ?_)
    · simp only [Prod.fst_add, table_fst, table_snd, map_sub]
      rw [form_symm z.1 y.1, form_symm z.1 x.1, form_symm y.1 x.1]
      module
    · simp only [Prod.snd_add, Submodule.coe_add, LinearMap.add_apply, table_fst, table_snd, map_sub, map_add,
        map_smul, LinearMap.sub_apply, Skew.move]
      module

/-- There is a turn for each pair of axes. -/
theorem turns (m : ℕ) : (m + 1) * m ≤ 2 * Module.finrank ℝ (Skew m) := by
  let f : (Pairs (m + 1) → ℝ) →ₗ[ℝ] Skew m :=
    { toFun := fun c => ∑ p, c p • ⟨rot p.1.1 p.1.2, rot_skew _ _⟩
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun c hc => ?_
    have h1 : ∑ p, c p • rot p.1.1 p.1.2 = (0 : (Fin (m + 1) → ℝ) →ₗ[ℝ] _) := by
      have := congrArg Subtype.val hc
      simpa [f] using this
    funext q
    obtain ⟨⟨i, j⟩, ij⟩ := q
    have ij : i < j := ij
    have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single j 1)) i
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single ⟨(i, j), ij⟩ (fun p _ hp => ?_) (by simp)] at h2
    · simp only [LinearMap.smul_apply, Pi.smul_apply, rot_apply, Table.turn, Table.δ, if_true, if_neg ij.ne,
        Pi.single_eq_same, LinearMap.zero_apply, Pi.zero_apply, smul_eq_mul] at h2
      have := sign_unit j
      show c ⟨(i, j), ij⟩ = 0
      linear_combination Light.sign m j * h2 - c ⟨(i, j), ij⟩ * this
    · obtain ⟨⟨a, b⟩, ab⟩ := p
      have ab : a < b := ab
      simp only [LinearMap.smul_apply, Pi.smul_apply, rot_apply, Table.turn, Table.δ, smul_eq_mul]
      by_cases hb : b = j
      · subst hb
        have ha : i ≠ a := fun e => hp (by subst e; rfl)
        rw [if_neg ha, if_neg ij.ne]; ring
      · rw [Pi.single_eq_of_ne hb]
        by_cases ha : a = j
        · subst ha
          rw [if_neg (ij.trans ab).ne]; ring
        · rw [Pi.single_eq_of_ne ha]; ring
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card] at this
  have two := pairs (m + 1)
  rw [Nat.add_sub_cancel] at two
  omega

/-- **The pattern exists for every curvature.** -/
theorem pattern (Λ : ℝ) : Ordered (G := Moves m) (table Λ) (LinearMap.fst ℝ _ _) (cone m) ∧
    (m + 1) * m ≤ 2 * Module.finrank ℝ (LinearMap.ker (LinearMap.fst ℝ (Fin (m + 1) → ℝ) (Skew m))) := by
  have turn : ∀ h : Moves m, h.1 = 0 → ∀ x, (table Λ h x).1 = h.2.1 x.1 := fun h hh x => by
    rw [table_fst, hh, map_zero, sub_zero]
  constructor
  · refine ⟨laws Λ, fun v => ⟨(v, 0), rfl⟩, fun h k hh hk => ?_, fun h hh al => ?_, cone_order m,
      fun h hh A hA => ?_, fun h hh al => ?_⟩
    · have hh : h.1 = 0 := hh
      have hk : k.1 = 0 := hk
      show (table Λ h k).1 = 0
      rw [turn h hh, hk, map_zero]
    · have hh : h.1 = 0 := hh
      refine Prod.ext hh (Subtype.ext <| LinearMap.ext fun v => ?_)
      exact (turn h hh (v, 0)).symm.trans (al (v, 0))
    · have hh : h.1 = 0 := hh
      have : A = h.2.1 := LinearMap.ext fun v => (hA (v, 0)).trans (turn h hh (v, 0))
      rw [this]
      exact cone_kept h.2.2
    · have hh : h.1 = 0 := hh
      have e : ∀ v, h.2.1 v = v := fun v => (turn h hh (v, 0)).symm.trans (al (v, 0))
      have := h.2.2 (Pi.single 0 1) (Pi.single 0 1)
      rw [e, form_single] at this
      simp [Light.sign] at this
  · rw [LinearMap.ker_fst, LinearMap.finrank_range_of_inj LinearMap.inr_injective]
    exact turns m

#print axioms cone_order
#print axioms cone_kept
#print axioms laws
#print axioms turns
#print axioms pattern
end Model
