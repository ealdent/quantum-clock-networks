import Light

/- The light cone is the only order that the moves of relativity keep. -/
namespace Sole
open Matrix Set Later Round Light

variable {m : ℕ} {C : Set (Fin (m + 1) → ℝ)}

/-- Later and earlier exchanged. -/
theorem back (O : Order C) : Order (-C) where
  closed := O.closed.neg
  add x hx y hy := by
    show -(x + y) ∈ C
    rw [neg_add]; exact O.add _ hx _ hy
  scale r hr x hx := by
    show -(r • x) ∈ C
    rw [← smul_neg]; exact O.scale r hr _ hx
  noloop x hx hx' := by
    have h : - -x ∈ C := hx'
    exact neg_eq_zero.mp (O.noloop _ hx h)
  room := by
    obtain ⟨p, hp⟩ := O.room
    refine ⟨-p, mem_interior.mpr ⟨-interior C, neg_subset_neg.mpr interior_subset, isOpen_interior.neg, ?_⟩⟩
    show - -p ∈ interior C
    rwa [neg_neg]

theorem Keeps_back {A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)} (K : Keeps A C) : Keeps A (-C) :=
  fun c hc start s => K (fun s => -c s) (fun s => by rw [map_neg]; exact (hc s).fun_neg) start s

/-- What is around a stretched direction. -/
theorem inside (O : Order C) {p : Fin (m + 1) → ℝ} {r : ℝ} (r0 : 0 < r) (hp : r • p ∈ interior C) :
    p ∈ interior C := by
  have sub : (fun x : Fin (m + 1) → ℝ => r • x) ⁻¹' interior C ⊆ C := fun x hx => by
    have := O.scale r⁻¹ (by positivity) _ (interior_subset hx)
    rwa [smul_smul, inv_mul_cancel₀ r0.ne', one_smul] at this
  exact interior_maximal sub (isOpen_interior.preimage (by fun_prop)) hp

/-- A turn of space keeps the interval. -/
theorem spin_skew (y z : Fin m → ℝ) (v w : Fin (m + 1) → ℝ) : form v (spin y z w) + form w (spin y z v) = 0 := by
  have e : ∀ (u : Fin m → ℝ) (v : Fin (m + 1) → ℝ), form v (pt 0 u) = -(pt 0 u ⬝ᵥ v) := fun u v => by
    rw [form_apply, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun i _ => by simp [Light.sign]; ring
  simp only [spin_apply, map_smul, map_sub, e, smul_eq_mul]
  ring

/-- **The speed is one.** An order that the moves of relativity keep, with
    the first axis inside, is the light cone. -/
theorem forward (three : 3 ≤ m) (O : Order C)
    (keep : ∀ A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ), (∀ x y, form x (A y) + form y (A x) = 0) → Keeps A C)
    (mid : Pi.single 0 1 ∈ interior C) : C = cone m := by
  obtain ⟨ρ, ρ0, h⟩ := round three O mid fun y z => keep _ (spin_skew y z)
  let i : Fin m := ⟨0, by omega⟩
  obtain ⟨T, t0, dT, -, -, stay⟩ := (keep _ (rot_skew 0 i.succ)).flow
  let u : Fin m → ℝ := Pi.single i 1
  have uu : u ⬝ᵥ u = 1 := by simp [u]
  let x : Fin (m + 1) → ℝ := pt 1 (ρ • u)
  have hx : x ∈ C := (h _ _).mpr ⟨zero_le_one, by
    rw [dotProduct_smul, smul_dotProduct, uu, smul_eq_mul, smul_eq_mul]; exact le_of_eq (by ring)⟩
  have inC : ∀ v : Fin (m + 1) → ℝ, v ∈ C ↔ 0 ≤ v 0 ∧ Fin.tail v ⬝ᵥ Fin.tail v ≤ (ρ * v 0) ^ 2 := fun v => by
    rw [← h, pt_self]
  have d : HasDerivAt (fun s => (ρ * T s x 0) * (ρ * T s x 0) - ∑ j : Fin m, T s x j.succ * T s x j.succ)
      (((ρ * rot 0 i.succ (T 0 x) 0) * (ρ * T 0 x 0) + (ρ * T 0 x 0) * (ρ * rot 0 i.succ (T 0 x) 0)) -
        ∑ j : Fin m, (rot 0 i.succ (T 0 x) j.succ * T 0 x j.succ + T 0 x j.succ * rot 0 i.succ (T 0 x) j.succ)) 0 := by
    refine HasDerivAt.sub ?_ (HasDerivAt.fun_sum fun j _ => (coord (dT x 0) j.succ).mul (coord (dT x 0) j.succ))
    exact ((coord (dT x 0) 0).const_mul ρ).mul ((coord (dT x 0) 0).const_mul ρ)
  have low : IsLocalMin
      (fun s => (ρ * T s x 0) * (ρ * T s x 0) - ∑ j : Fin m, T s x j.succ * T s x j.succ) 0 :=
    Filter.Eventually.of_forall fun s => by
      have h1 := ((inC _).mp (stay s x hx)).2
      show (ρ * T 0 x 0) * (ρ * T 0 x 0) - ∑ j : Fin m, T 0 x j.succ * T 0 x j.succ ≤
        (ρ * T s x 0) * (ρ * T s x 0) - ∑ j : Fin m, T s x j.succ * T s x j.succ
      have h2 : (ρ * T 0 x 0) * (ρ * T 0 x 0) - ∑ j : Fin m, T 0 x j.succ * T 0 x j.succ = 0 := by
        rw [t0]
        have : ∑ j : Fin m, x j.succ * x j.succ = ρ * ρ := by
          show (ρ • u) ⬝ᵥ (ρ • u) = _
          rw [dotProduct_smul, smul_dotProduct, uu, smul_eq_mul, smul_eq_mul]; ring
        rw [this]; simp [x]
      rw [h2, sub_nonneg]
      calc ∑ j : Fin m, T s x j.succ * T s x j.succ ≤ (ρ * T s x 0) ^ 2 := h1
        _ = _ := by ring
  have e := low.hasDerivAt_eq_zero d
  rw [t0] at e
  have r1 : rot 0 i.succ x 0 = -ρ := by
    simp [rot_apply, Table.turn, Table.δ, Light.sign, x, u, (Fin.succ_ne_zero i).symm]
  have r2 : ∀ j : Fin m, rot 0 i.succ x j.succ = -u j := fun j => by
    by_cases hj : j = i
    · subst hj; simp [rot_apply, Table.turn, Table.δ, Light.sign, x, u]
    · simp [rot_apply, Table.turn, Table.δ, Light.sign, x, u, hj]
  have s1 : ∑ j : Fin m, (rot 0 i.succ x j.succ * x j.succ + x j.succ * rot 0 i.succ x j.succ) = -(2 * ρ) := by
    have : ∀ j : Fin m, rot 0 i.succ x j.succ * x j.succ + x j.succ * rot 0 i.succ x j.succ =
        -(2 * ρ) * (u j * u j) := fun j => by
      rw [r2]; simp [x]; ring
    simp only [this, ← Finset.mul_sum]
    rw [show ∑ j, u j * u j = 1 from uu, mul_one]
  rw [s1, r1] at e
  have x0 : x 0 = 1 := rfl
  rw [x0] at e
  have ρ1 : ρ = 1 := by
    have : ρ * ((1 - ρ) * (1 + ρ)) = 0 := by linear_combination (1 / 2 : ℝ) * e
    rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ρ0.ne') with h | h <;> linarith
  subst ρ1
  ext v
  rw [inC, one_mul]
  refine and_congr Iff.rfl ?_
  rw [show Fin.tail v ⬝ᵥ Fin.tail v = ∑ j : Fin m, v j.succ ^ 2 from
    Finset.sum_congr rfl fun j _ => (sq _).symm]

/-- **The light cone is the only one.** An order that the moves of relativity
    keep is the light cone, or the light cone with past and future
    exchanged. -/
theorem lone (three : 3 ≤ m) (O : Order C)
    (keep : ∀ A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ), (∀ x y, form x (A y) + form y (A x) = 0) → Keeps A C) :
    C = cone m ∨ C = -cone m := by
  -- a direction with room around it and some time in it
  obtain ⟨p, hp, p0⟩ : ∃ p ∈ interior C, p 0 ≠ 0 := by
    obtain ⟨p, hp⟩ := O.room
    by_cases p0 : p 0 = 0
    · obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      refine ⟨p + Pi.single 0 (ε / 2), hε ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        linarith
      · rw [Pi.add_apply, p0, zero_add, Pi.single_eq_same]; positivity
    · exact ⟨p, hp, p0⟩
  have spinning : ∀ y z : Fin m → ℝ, Keeps (spin y z) C := fun y z => keep _ (spin_skew y z)
  let R : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x => pt (x 0) (-Fin.tail x)
  have contR : Continuous R := pt_cont (continuous_apply 0)
    (continuous_neg.comp (continuous_pi fun j => continuous_apply j.succ))
  have RR : ∀ x, R (R x) = x := fun x => by
    show pt (x 0) (- -Fin.tail x) = x
    rw [neg_neg, pt_self]
  have RC : ∀ x ∈ C, R x ∈ C := fun x hx =>
    size three spinning (y := Fin.tail x) (by simp) (by rwa [pt_self])
  have hRp : R p ∈ interior C := by
    refine interior_maximal (t := R ⁻¹' interior C) (fun x hx => ?_) (isOpen_interior.preimage contR) ?_
    · have := RC _ (interior_subset hx)
      rwa [RR] at this
    · show R (R p) ∈ interior C
      rwa [RR]
  have sum : p + R p ∈ interior C := by
    refine interior_maximal (t := (fun x => x - R p) ⁻¹' interior C) (fun x hx => ?_)
      (isOpen_interior.preimage (by fun_prop)) ?_
    · have := O.add _ (interior_subset hx) _ (interior_subset hRp)
      rwa [sub_add_cancel] at this
    · show p + R p - R p ∈ interior C
      rwa [add_sub_cancel_right]
  have e : p + R p = (2 * p 0) • (Pi.single 0 1 : Fin (m + 1) → ℝ) := by
    conv_lhs => rw [← pt_self p]
    show pt (p 0) (Fin.tail p) + pt (p 0) (-Fin.tail p) = _
    rw [pt_add, add_neg_cancel, pt_first, pt_smul, smul_zero, mul_one, two_mul]
  rw [e] at sum
  rcases lt_or_gt_of_ne p0 with neg | pos
  · right
    have hb : Pi.single 0 1 ∈ interior (-C) := by
      refine inside (back O) (r := -(2 * p 0)) (by linarith) ?_
      refine mem_interior.mpr ⟨-interior C, neg_subset_neg.mpr interior_subset, isOpen_interior.neg, ?_⟩
      show -(-(2 * p 0) • (Pi.single 0 1 : Fin (m + 1) → ℝ)) ∈ interior C
      rwa [neg_smul, neg_neg]
    rw [← forward three (back O) (fun A hA => Keeps_back (keep A hA)) hb, neg_neg]
  · left
    exact forward three O keep (inside O (by linarith) sum)

#print axioms spin_skew
#print axioms forward
#print axioms lone
end Sole
