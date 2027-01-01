import Follow

/- What happens to one wave from arrival to arrival. When a new wave comes in, the energy of the companions of an old wave makes a small jump. All jumps together stay finite. -/
namespace Driven
open Complex Set Fields Budget Hush Realm Follow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {U : World E} {o : ℕ} {x y : ℝ → E}

/-- **From arrival to arrival.** J n is room for all jumps after arrival n. -/
theorem chain (h : U.Holds) {Φ Φ' P : ℕ → ℝ → ℝ} {J : ℕ → ℝ} {μ c C q : ℝ} {n₀ M : ℕ} (q0 : 0 < q) (c0 : 0 ≤ c) (C0 : 0 ≤ C) (J0 : ∀ n, 0 ≤ J n)
    (d : ∀ n, n₀ ≤ n → n < M → ∀ s ∈ U.D n, HasDerivWithinAt (Φ n) (Φ' n s) (U.D n) s) (le : ∀ n, n₀ ≤ n → n < M → ∀ s ∈ U.D n, Φ' n s ≤ -(2 * μ / s) * Φ n s + 2 * Real.sqrt (Φ n s) * P n s)
    (hP : ∀ n, n₀ ≤ n → n < M → ∀ s ∈ U.D n, s ^ μ * P n s ≤ C * s ^ (-q - 1))
    (jump : ∀ n, n₀ ≤ n → n + 1 < M → U.S (n + 1) ^ (2 * μ) * Φ (n + 1) (U.S (n + 1)) + J (n + 1) ≤ U.S (n + 1) ^ (2 * μ) * Φ n (U.S (n + 1)) + J n)
    (start : U.S n₀ ^ (2 * μ) * Φ n₀ (U.S n₀) + J n₀ ≤ c ^ 2) :
    ∀ n, n₀ ≤ n → n < M → ∀ s ∈ U.D n, Real.sqrt (Φ n s) ≤ (c + C / q * U.S n₀ ^ (-q)) * s ^ (-μ) := by
  set v : ℝ → ℝ := fun s => C / q * (U.S n₀ ^ (-q) - s ^ (-q)) with hv
  have v0 : ∀ n, n₀ ≤ n → ∀ s, U.S n ≤ s → 0 ≤ v s := fun n l s hs => by
    have : s ^ (-q) ≤ U.S n₀ ^ (-q) := Real.rpow_le_rpow_of_nonpos (h.Sp n₀) ((h.mono l).trans hs) (by linarith)
    exact mul_nonneg (by positivity) (by linarith)
  have one : ∀ n, n₀ ≤ n → n < M → U.S n ^ (2 * μ) * Φ n (U.S n) + J n ≤ (c + v (U.S n)) ^ 2 → ∀ s ∈ U.D n, s ^ (2 * μ) * Φ n s + J n ≤ (c + v s) ^ 2 := fun n l lM st s hs => by
    have sub : Icc (U.S n) s ⊆ U.D n := Icc_subset_Icc_right hs.2
    refine weighted (f := fun s => C * s ^ (-q - 1)) (h.Sp n) hs.1 (fun t ht => (d n l lM t (sub ht)).mono sub) (fun t ht => ?_) (fun t ht => ?_) (J0 n) (fun t ht => le n l lM t (sub ht)) (fun t ht => hP n l lM t (sub ht)) (fun t ht => add_nonneg c0 (v0 n l t ht.1)) st
    · have k := ((Wavelength.power_rate (-q) (h.pos ht.1)).const_sub (U.S n₀ ^ (-q))).const_mul (C / q)
      refine (k.congr_deriv ?_).hasDerivWithinAt
      field_simp
    · have := h.pos ht.1; positivity
  have all : ∀ n, n₀ ≤ n → n < M → ∀ s ∈ U.D n, s ^ (2 * μ) * Φ n s + J n ≤ (c + v s) ^ 2 := fun n l => by
    induction n, l using Nat.le_induction with
    | base => exact fun lM => one n₀ le_rfl lM (by simpa [hv] using start)
    | succ n l ih => exact fun lM => one (n + 1) (by omega) lM ((jump n l lM).trans (ih (by omega) _ (at_door h n).1))
  intro n l lM s hs
  have p := h.pos hs.1
  have k := all n l lM s hs
  have vs : c + v s ≤ c + C / q * U.S n₀ ^ (-q) := by
    have := Real.rpow_nonneg p.le (-q)
    have : 0 ≤ C / q * s ^ (-q) := by positivity
    simp only [hv]; linarith
  have := J0 n
  exact (root_le p (add_nonneg c0 (v0 n l s hs.1)) (by linarith)).trans (mul_le_mul_of_nonneg_right vs (Real.rpow_nonneg p.le _))

theorem keeps {i : ℕ} {B : Op E} {u : E} (c : Commute B (U.door i)) (q : U.door i u = u) : U.door i (B u) = B u := by
  have := congrArg (fun R : Op E => R u) c.eq
  simp only [Module.End.mul_apply] at this
  rw [← this, q]

/-- Different waves at the size at which wave n + 1 comes in. -/
theorem apart (h : U.Holds) {n i : ℕ} (l : i ≤ n) : let s := U.S (n + 1)
    Commute (U.K (n + 1) s) (ls U i s) ∧ Commute (U.K (n + 1) s) (ms U i s) ∧ Commute (ls U i s) (U.door (n + 1)) ∧ Commute (ms U i s) (U.door (n + 1)) ∧ Commute (U.W i s) (U.door (n + 1)) ∧ Commute (U.K (n + 1) s) (U.W i s) := by
  intro s
  have li : U.S i ≤ s := h.mono (by omega)
  have ne : n + 1 ≠ i := by omega
  have k := fun σ => h.Kp σ (n + 1) i ne s s le_rfl li
  have d := fun σ => h.pp σ true i (n + 1) ne.symm s s li le_rfl
  refine ⟨?_, ?_, ?_, ?_, h.Wp true i (n + 1) ne.symm s s li le_rfl, h.KW (n + 1) i ne s s le_rfl li⟩
  · exact ((Commute.one_right _).sub_right ((k true).smul_right _)).sub_right ((k false).smul_right _)
  · exact ((k true).smul_right _).sub_right ((k false).smul_right _)
  · exact ((Commute.one_left _).sub_left ((d true).smul_left _)).sub_left ((d false).smul_left _)
  · exact ((d true).smul_left _).sub_left ((d false).smul_left _)

/-- **The jump.** B is one, or the energy of the old wave. The part that comes in is at right angles to all that was there. -/
theorem jump (h : U.Holds) (R : U.Run o x y) {n i : ℕ} (l : o ≤ n) (il : i ≤ n) {B : ℝ → Op E} (Bd : Commute (B (U.S (n + 1))) (U.door (n + 1))) :
    energy (U.T (n + 1)) (fun s => B s (X (ls U i) (ms U i) x y s)) (fun s => B s (Y (U.T (n + 1)) (ls U i) (ms U i) x y s)) (U.S (n + 1)) =
      energy (U.T n) (fun s => B s (X (ls U i) (ms U i) x y s)) (fun s => B s (Y (U.T n) (ls U i) (ms U i) x y s)) (U.S (n + 1)) + ‖(B (U.S (n + 1)) * ms U i (U.S (n + 1))) (U.K (n + 1) (U.S (n + 1)) (x (U.S (n + 1))))‖ ^ 2 := by
  obtain ⟨c1, c2, c3, c4, -, -⟩ := apart h il
  obtain ⟨d1, d2⟩ := at_door h n
  obtain ⟨qx, qy⟩ := still h R l (n + 1) (Nat.lt_succ_self n) _ d1
  have cT := h.outside (Nat.lt_succ_self n) d1
  set s := U.S (n + 1) with hs
  set K := U.K (n + 1) s with hK
  have qX : U.door (n + 1) (X (ls U i) (ms U i) x y s) = X (ls U i) (ms U i) x y s := by
    unfold X; rw [map_sub, keeps c3 qx, keeps c4 qy]
  have qY : U.door (n + 1) (Y (U.T n) (ls U i) (ms U i) x y s) = Y (U.T n) (ls U i) (ms U i) x y s := by
    unfold Y
    rw [map_add, keeps (c3.add_left (((cT.mul_left c3).sub_left (c3.mul_left cT)).smul_left _)) qy, keeps (c4.add_left (((c4.mul_left cT).add_left (cT.mul_left c4)).smul_left _)) qx]
  have eY : Y (U.T (n + 1)) (ls U i) (ms U i) x y s = Y (U.T n) (ls U i) (ms U i) x y s + ms U i s (K (x s)) := by
    have e1 : (U.T n s + K) * ls U i s - ls U i s * (U.T n s + K) = U.T n s * ls U i s - ls U i s * U.T n s := by
      have := c1.eq
      calc _ = U.T n s * ls U i s - ls U i s * U.T n s + (K * ls U i s - ls U i s * K) := by noncomm_ring
        _ = _ := by rw [this]; abel
    have e2 : ms U i s * (U.T n s + K) + (U.T n s + K) * ms U i s = ms U i s * U.T n s + U.T n s * ms U i s + (2 : ℂ) • (ms U i s * K) := by
      have := c2.eq
      calc _ = ms U i s * U.T n s + U.T n s * ms U i s + (ms U i s * K + K * ms U i s) := by noncomm_ring
        _ = _ := by rw [this, two_smul]
    unfold Y
    rw [step, ← hK, e1, e2]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]
    module
  have kick : U.door (n + 1) ((B s * ms U i s) (K (x s))) = 0 := by
    have c : Commute (B s * ms U i s) (U.door (n + 1)) := Bd.mul_left c4
    have z := (h.quiet true (n + 1) s le_rfl).none
    have := congrArg (fun R : Op E => R (K (x s))) c.eq
    simp only [Module.End.mul_apply] at this ⊢
    rw [← this]
    have z2 : U.door (n + 1) (K (x s)) = 0 := by
      calc _ = U.door (n + 1) (K (U.door (n + 1) (x s))) := by rw [qx]
        _ = (U.p true (n + 1) s * K * U.p true (n + 1) s) (x s) := rfl
        _ = 0 := by rw [z]; rfl
    rw [z2, map_zero, map_zero]
  have qBX := keeps Bd qX
  have qBY := keeps Bd qY
  set v := B s (Y (U.T n) (ls U i) (ms U i) x y s) with hv
  set w := (B s * ms U i s) (K (x s)) with hw
  have orth : inner ℂ v w = 0 := by
    calc _ = inner ℂ (U.door (n + 1) v) w := by rw [qBY]
      _ = inner ℂ v (U.door (n + 1) w) := (h.quiet true (n + 1) s le_rfl).asks.sym _ _
      _ = 0 := by rw [kick, inner_zero_right]
  have pyth : ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    have := @norm_add_sq ℂ E _ _ _ v w
    rw [orth] at this; simpa using this
  unfold energy
  beta_reduce
  rw [eY, map_add, step, LinearMap.add_apply, ← add_assoc, inner_add_right _ _ (U.K (n + 1) (U.S (n + 1)) _), no_heat h qBX qBX, add_zero]
  change ‖v + w‖ ^ 2 + _ = _
  rw [pyth]; ring

/-- How a wave comes in. Its two companions are zero and minus half its energy on y. -/
theorem enters (h : U.Holds) {i : ℕ} (qx : U.door i (x (U.S i)) = x (U.S i)) (qy : U.door i (y (U.S i)) = y (U.S i)) :
    X (ls U i) (ms U i) x y (U.S i) = 0 ∧ Y (U.T i) (ls U i) (ms U i) x y (U.S i) = -((1 / 2 : ℂ) • U.K i (U.S i) (y (U.S i))) := by
  have aD : U.S i ∈ U.D i := ⟨le_rfl, h.mono (Nat.le_succ i)⟩
  have em0 : ms U i (U.S i) = 0 := by unfold ms Hush.em; rw [h.same i, sub_self]
  have el0 : ls U i (U.S i) = 1 - U.door i := by
    unfold ls Hush.el; rw [h.same i]; change 1 - (1 / 2 : ℂ) • U.door i - (1 / 2 : ℂ) • U.door i = _; module
  have c := ((h.others le_rfl aD).2.2.1 true).eq
  have z : U.door i (U.K i (U.S i) (y (U.S i))) = 0 := by
    calc _ = (U.p true i (U.S i) * U.K i (U.S i) * U.p true i (U.S i)) (y (U.S i)) := by
          change U.door i (U.K i (U.S i) (y (U.S i))) = U.door i (U.K i (U.S i) (U.door i (y (U.S i)))); rw [qy]
      _ = 0 := by rw [(h.quiet true i _ le_rfl).none]; rfl
  have T0 : (U.T i (U.S i) * ls U i (U.S i) - ls U i (U.S i) * U.T i (U.S i)) (y (U.S i)) = -U.K i (U.S i) (y (U.S i)) := by
    have e : U.T i (U.S i) * (1 - U.door i) - (1 - U.door i) * U.T i (U.S i) = U.door i * U.K i (U.S i) - U.K i (U.S i) * U.door i := by
      calc _ = U.door i * U.K i (U.S i) - U.K i (U.S i) * U.door i + (U.p true i (U.S i) * (U.T i (U.S i) - U.K i (U.S i)) - (U.T i (U.S i) - U.K i (U.S i)) * U.p true i (U.S i)) := by
            change _ = U.p true i (U.S i) * U.K i (U.S i) - U.K i (U.S i) * U.p true i (U.S i) + _
            change U.T i (U.S i) * (1 - U.p true i (U.S i)) - (1 - U.p true i (U.S i)) * U.T i (U.S i) = _
            noncomm_ring
        _ = _ := by rw [c]; abel
    rw [el0, e, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, z, qy, zero_sub]
  constructor
  · unfold X; rw [em0, el0]; simp [qx]
  · unfold Y
    rw [LinearMap.add_apply, LinearMap.smul_apply, T0, em0, el0]
    simp [qy]

/-- The room for all jumps after arrival n, if each jump is at most c²/S⁴. -/
noncomputable def room (U : World E) (i : ℕ) (n : ℕ) : ℝ := 4 * U.ν / (U.S i ^ 2 + ((n : ℝ) + 1) / U.ν)

theorem room_le (h : U.Holds) (i n : ℕ) : 0 ≤ room U i n ∧ room U i n ≤ 4 * U.ν / U.S i ^ 2 ∧ (i ≤ n → (U.S (n + 1) ^ 2)⁻¹ ^ 2 + room U i (n + 1) ≤ room U i n) := by
  have ν0 := h.ν0; have Si := h.Sp i; have Sn := h.Sp (n + 1)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨by unfold room; positivity, by unfold room; gcongr; exact le_add_of_nonneg_right (by positivity), fun l => ?_⟩
  have r := h.room (n + 1)
  push_cast at r
  have g1 : U.S i ^ 2 ≤ U.S (n + 1) ^ 2 := by have := h.mono (show i ≤ n + 1 by omega); gcongr
  set u := U.S (n + 1) ^ 2 with hu
  set a := U.S i ^ 2 with ha
  have u0 : 0 < u := by positivity
  have a0 : 0 < a := by positivity
  have g2 : ((n : ℝ) + 1 + 1) / U.ν ≤ u := by rw [div_le_iff₀ ν0]; linarith
  set c := a + ((n : ℝ) + 1 + 1) / U.ν with hc
  have hcn : a + ((n : ℝ) + 1) / U.ν = c - 1 / U.ν := by rw [hc]; ring
  have p1 : 0 < c - 1 / U.ν := by rw [← hcn]; positivity
  have p2 : 0 < c := by rw [hc]; positivity
  have cu : c ≤ 2 * u := by linarith
  have k : u⁻¹ ^ 2 ≤ 4 / c ^ 2 := by
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have k2 : 4 / c ^ 2 ≤ 4 * U.ν / (c - 1 / U.ν) - 4 * U.ν / c := by
    have e : 4 * U.ν / (c - 1 / U.ν) - 4 * U.ν / c = 4 / (c * (c - 1 / U.ν)) := by
      have d : U.ν * (1 / U.ν) = 1 := by field_simp
      rw [div_sub_div _ _ p1.ne' p2.ne', div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (4 * c * (c - 1 / U.ν)) * d
    rw [e]
    have : 0 < 1 / U.ν := by positivity
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  unfold room
  push_cast
  rw [← ha, hcn, ← hc]; linarith

#print axioms chain
#print axioms jump
#print axioms enters
#print axioms room_le
end Driven
