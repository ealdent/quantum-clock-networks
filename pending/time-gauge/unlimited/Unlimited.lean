import Bounded

/- **One time for ever, with waves whose energy has no upper limit.** -/
namespace Unlimited
open Complex Set Filter Topology Fields Budget Hush Realm Follow Driven Single Heavier Circle Bounded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {U : World E} {o : ℕ} {x y : ℝ → E}

/-- **A quantity that Schrödinger's equation carries along** in the part σ, from arrival m on. The number a bounds its size, and a γ how strongly it notices the energies. It belongs to the
    matter and to waves that came in before. -/
structure Notices (U : World E) (σ : Bool) (A : ℝ → Op E) (a γ : ℝ) (m : ℕ) : Prop where
  a0 : 0 ≤ a
  γ0 : 0 ≤ γ
  moves : ∀ n, m ≤ n → Moves (U.V n) (U.D n) A (fun s => (-(World.sg σ) * I * (U.κ s / 2) : ℂ) • (U.T n s * A s - A s * U.T n s))
  size : ∀ n, m ≤ n → ∀ s ∈ U.D n, Bd (A s) a
  once : ∀ n, m ≤ n → ∀ s ∈ U.D n, Bd (U.T n s * A s - A s * U.T n s) (a * (γ * s ^ (-(4 / 3) : ℝ)))
  twice : ∀ n, m ≤ n → ∀ s ∈ U.D n, Bd (U.T n s * (U.T n s * A s - A s * U.T n s) - (U.T n s * A s - A s * U.T n s) * U.T n s) (a * (γ * s ^ (-(4 / 3) : ℝ)) / s)
  turn : ∀ n, m ≤ n → ∀ s ∈ U.D n, Bd (U.T' n s * A s - A s * U.T' n s) (a * (γ * s ^ (-(4 / 3) : ℝ)) / s)
  later : ∀ n, m ≤ n → Commute (A (U.S (n + 1))) (U.K (n + 1) (U.S (n + 1))) ∧ Commute (A (U.S (n + 1))) (U.door (n + 1))

theorem sg_sq (σ : Bool) : World.sg σ * World.sg σ = 1 ∧ ‖World.sg σ‖ = 1 ∧ (starRingEnd ℂ) (World.sg σ) = World.sg σ := by cases σ <;> simp [World.sg]

noncomputable def lA (A : ℝ → Op E) (s : ℝ) : Op E := (1 / 2 : ℂ) • A s
noncomputable def mA (σ : Bool) (A : ℝ → Op E) (s : ℝ) : Op E := (-(World.sg σ) * (I / 2) : ℂ) • A s

theorem nm (σ : Bool) : ‖(-(World.sg σ) * (I / 2) : ℂ)‖ = 1 / 2 := by rw [norm_mul, norm_neg, (sg_sq σ).2.1]; simp

/-- The quantity A as a question to the whole constraint. -/
theorem asked {σ : Bool} {A : ℝ → Op E} {a γ : ℝ} {m : ℕ} (h : U.Holds) (R : U.Run o x y) (f : Notices U σ A a γ m) {n : ℕ} (l : o ≤ n) (l' : m ≤ n) :
    Nearly (U.V n) (U.D n) U.κ (U.T n) (X (lA A) (mA σ A) x y) (Y (U.T n) (lA A) (mA σ A) x y) (fun _ => 0) (gap U.κ (U.T n) (U.T' n) (lA A) (mA σ A) x y) := by
  have e : (I * I : ℂ) = -1 := I_mul_I
  have q := (sg_sq σ).1
  have ml : Moves (U.V n) (U.D n) (lA A) (fun s => (U.κ s / 2 : ℂ) • (U.T n s * mA σ A s - mA σ A s * U.T n s)) := ((f.moves n l').smul (1 / 2)).congr fun s _ => by
    unfold mA; rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, smul_smul]; congr 1; ring
  have mm : Moves (U.V n) (U.D n) (mA σ A) (fun s => -(U.κ s / 2 : ℂ) • (U.T n s * lA A s - lA A s * U.T n s)) := ((f.moves n l').smul (-(World.sg σ) * (I / 2))).congr fun s _ => by
    unfold lA; rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, smul_smul]; congr 1
    linear_combination (World.sg σ * World.sg σ * U.κ s / 4) * e - (U.κ s / 4 : ℂ) * q
  obtain ⟨x1, -, x2, y2⟩ := companions (R.solves n l) (h.mT n) ml mm
  exact ⟨x1, fun s hs => (x2 s hs).congr_deriv (add_zero _).symm, y2⟩

/-- What the constraint adds to Schrödinger's equation for A. -/
theorem gapA {σ : Bool} {A : ℝ → Op E} {a γ : ℝ} {m : ℕ} (h : U.Holds) (f : Notices U σ A a γ m) {n : ℕ} (l' : m ≤ n) {s : ℝ} (hs : s ∈ U.D n) : let q := a * (γ * s ^ (-(4 / 3) : ℝ))
    ‖gap U.κ (U.T n) (U.T' n) (lA A) (mA σ A) x y s‖ ≤ U.κ s * (1 / 2 * q * ‖U.T n s (x s)‖ + 1 / 8 * (q / s) * (‖x s‖ + ‖y s‖)) + 1 / 4 * (q / s) * (‖x s‖ + ‖y s‖) + 1 / 2 * a * ‖U.T' n s (x s)‖ := by
  intro q
  have p := h.pos hs.1
  have κ0 : 0 ≤ U.κ s := mul_nonneg h.k0.le p.le
  have o1 := f.once n l' s hs (U.T n s (x s))
  have o2 := f.twice n l' s hs (x s)
  have o3 := f.twice n l' s hs (y s)
  have o4 := f.turn n l' s hs (x s)
  have o5 := f.turn n l' s hs (y s)
  have o6 := f.size n l' s hs (U.T' n s (x s))
  set T := U.T n s with hT
  set T' := U.T' n s with hT'
  have e : gap U.κ (U.T n) (U.T' n) (lA A) (mA σ A) x y s = -(U.κ s / 2 : ℂ) • (T * A s - A s * T) (T (x s)) - (U.κ s / 8 : ℂ) • (T * (T * A s - A s * T) - (T * A s - A s * T) * T) (x s) +
      (-(World.sg σ) * (I / 2) : ℂ) • A s (T' (x s)) + (1 / 2 : ℂ) • (-(World.sg σ) * (I / 2) : ℂ) • (T' * A s - A s * T') (x s) + (U.κ s / 4 : ℂ) • (-(World.sg σ) * (I / 2) : ℂ) • (T * (T * A s - A s * T) - (T * A s - A s * T) * T) (y s) +
        (1 / 4 : ℂ) • (T' * A s - A s * T') (y s) := by
    simp only [gap, lA, mA, ← hT, ← hT', LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sub, map_smul]
    module
  have nκ : ‖(U.κ s : ℂ)‖ = U.κ s := by rw [norm_real, Real.norm_of_nonneg κ0]
  have n1 : ‖(U.κ s / 2 : ℂ)‖ = U.κ s / 2 := by rw [norm_div, nκ]; norm_num
  have n8 : ‖(U.κ s / 8 : ℂ)‖ = U.κ s / 8 := by rw [norm_div, nκ]; norm_num
  have n4 : ‖(U.κ s / 4 : ℂ)‖ = U.κ s / 4 := by rw [norm_div, nκ]; norm_num
  have n2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have n3 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl).trans ?_)
  simp only [norm_smul, norm_neg, n1, n8, n4, n2, n3, nm]
  calc _ ≤ U.κ s / 2 * (q * ‖T (x s)‖) + U.κ s / 8 * (q / s * ‖x s‖) + 1 / 2 * (a * ‖T' (x s)‖) + 1 / 2 * (1 / 2 * (q / s * ‖x s‖)) + U.κ s / 4 * (1 / 2 * (q / s * ‖y s‖)) + 1 / 4 * (q / s * ‖y s‖) := by gcongr
    _ = _ := by ring

/-- The two forms together. -/
noncomputable def meter (U : World E) (σ : Bool) (A : ℝ → Op E) (x y : ℝ → E) (n : ℕ) (s : ℝ) : ℂ :=
  form (U.T n) x y (X (lA A) (mA σ A) x y) (Y (U.T n) (lA A) (mA σ A) x y) s + World.sg σ * I * flow x y (X (lA A) (mA σ A) x y) (Y (U.T n) (lA A) (mA σ A) x y) s

theorem symT' (h : U.Holds) {n : ℕ} {s : ℝ} (hs : s ∈ U.D n) : (U.T' n s).IsSymmetric := fun u v => by
  have g : ∀ i ∈ Finset.range (n + 1), U.S i ≤ s := fun i hi => h.into (by have := Finset.mem_range.mp hi; omega) hs
  simp only [World.T', LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, inner_add_left, inner_add_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_ofReal, h.symH u v]
  congr 1
  exact Finset.sum_congr rfl fun i hi => h.symK' i s (g i hi) u v

/-- **The meter hardly moves.** -/
theorem meter_rate {σ : Bool} {A : ℝ → Op E} {a γ : ℝ} {m : ℕ} (h : U.Holds) (R : U.Run o x y) (f : Notices U σ A a γ m) {n : ℕ} (l : o ≤ n) (l' : m ≤ n) {s : ℝ} (hs : s ∈ U.D n) :
    ∃ d : ℂ, HasDerivWithinAt (meter U σ A x y n) d (U.D n) s ∧ ‖d‖ ≤ ‖U.T' n s (x s)‖ * (1 / 2 * a * (‖x s‖ + ‖y s‖)) + (‖x s‖ + ‖y s‖) * ‖gap U.κ (U.T n) (U.T' n) (lA A) (mA σ A) x y s‖ := by
  have b := asked h R f l l'
  have a' := nearly (R.solves n l)
  have sy : ∀ s ∈ U.D n, (U.T n s).IsSymmetric := fun s hs => h.symT hs
  refine ⟨_, (form_rate sy (h.mT n) a' b hs).add ((flow_rate sy a' b hs).const_mul (World.sg σ * I)), ?_⟩
  simp only [inner_zero_right, inner_zero_left, add_zero, sub_zero]
  have nX : ‖X (lA A) (mA σ A) x y s‖ ≤ 1 / 2 * a * (‖x s‖ + ‖y s‖) := by
    have k1 := f.size n l' s hs (x s)
    have k2 := f.size n l' s hs (y s)
    unfold X lA mA
    simp only [LinearMap.smul_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, nm, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have e1 : ‖inner ℂ (x s) (U.T' n s (X (lA A) (mA σ A) x y s))‖ ≤ ‖U.T' n s (x s)‖ * (1 / 2 * a * (‖x s‖ + ‖y s‖)) := by
    rw [← symT' h hs]; exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left nX (norm_nonneg _))
  have e2 := norm_inner_le_norm (𝕜 := ℂ) (y s) (gap U.κ (U.T n) (U.T' n) (lA A) (mA σ A) x y s)
  have e3 : ‖World.sg σ * I * inner ℂ (x s) (gap U.κ (U.T n) (U.T' n) (lA A) (mA σ A) x y s)‖ ≤ ‖x s‖ * ‖gap U.κ (U.T n) (U.T' n) (lA A) (mA σ A) x y s‖ := by
    rw [norm_mul, norm_mul, (sg_sq σ).2.1, norm_I, one_mul, one_mul]; exact norm_inner_le_norm _ _
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2)) e3).trans (le_of_eq ?_))
  ring

/-- **An arrival does not move the meter at all.** -/
theorem meter_step {σ : Bool} {A : ℝ → Op E} {a γ : ℝ} {m : ℕ} (h : U.Holds) (R : U.Run o x y) (f : Notices U σ A a γ m) {n : ℕ} (l : o ≤ n) (l' : m ≤ n) : meter U σ A x y (n + 1) (U.S (n + 1)) = meter U σ A x y n (U.S (n + 1)) := by
  obtain ⟨d1, -⟩ := at_door h n
  obtain ⟨qx, qy⟩ := still h R l (n + 1) (Nat.lt_succ_self n) _ d1
  obtain ⟨c1, c2⟩ := f.later n l'
  set s := U.S (n + 1) with hs
  set K := U.K (n + 1) s with hK
  have cl : Commute (lA A s) (U.door (n + 1)) := c2.smul_left _
  have cm : Commute (mA σ A s) (U.door (n + 1)) := c2.smul_left _
  have qX : U.door (n + 1) (X (lA A) (mA σ A) x y s) = X (lA A) (mA σ A) x y s := by unfold X; rw [map_sub, keeps cl qx, keeps cm qy]
  have eY : Y (U.T (n + 1)) (lA A) (mA σ A) x y s = Y (U.T n) (lA A) (mA σ A) x y s + K (mA σ A s (x s)) := by
    have e1 : (U.T n s + K) * lA A s - lA A s * (U.T n s + K) = U.T n s * lA A s - lA A s * U.T n s := by
      have := (c1.smul_left (1 / 2 : ℂ)).eq
      change lA A s * K = K * lA A s at this
      calc _ = U.T n s * lA A s - lA A s * U.T n s + (K * lA A s - lA A s * K) := by noncomm_ring
        _ = _ := by rw [this]; abel
    have e2 : mA σ A s * (U.T n s + K) + (U.T n s + K) * mA σ A s = mA σ A s * U.T n s + U.T n s * mA σ A s + (2 : ℂ) • (K * mA σ A s) := by
      have := (c1.smul_left (-(World.sg σ) * (I / 2) : ℂ)).eq
      change mA σ A s * K = K * mA σ A s at this
      calc _ = mA σ A s * U.T n s + U.T n s * mA σ A s + (mA σ A s * K + K * mA σ A s) := by noncomm_ring
        _ = _ := by rw [this, two_smul]
    unfold Y
    rw [step, ← hK, e1, e2]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply]
    module
  have qm : U.door (n + 1) (mA σ A s (x s)) = mA σ A s (x s) := keeps cm qx
  have z1 : inner ℂ (y s) (K (mA σ A s (x s))) = 0 := no_heat h qy qm
  have z2 : inner ℂ (x s) (K (mA σ A s (x s))) = 0 := no_heat h qx qm
  have z3 : inner ℂ (x s) (K (X (lA A) (mA σ A) x y s)) = 0 := no_heat h qx qX
  unfold meter form flow
  rw [eY, step, ← hK, LinearMap.add_apply]
  simp only [inner_add_right, z1, z2, z3, add_zero]

/-- The meter shows the mean of A in the part σ, up to what dies out. -/
theorem meter_shows {σ : Bool} {A : ℝ → Op E} {a γ : ℝ} {m : ℕ} (h : U.Holds) (f : Notices U σ A a γ m) {n : ℕ} (l' : m ≤ n) {s : ℝ} (hs : s ∈ U.D n) : let q := a * (γ * s ^ (-(4 / 3) : ℝ))
    ‖inner ℂ (side x y σ s) (A s (side x y σ s)) - meter U σ A x y n s‖ ≤ ‖U.T n s (x s)‖ * (a * (‖x s‖ + ‖y s‖)) + 1 / 4 * q * (‖x s‖ + ‖y s‖) ^ 2 := by
  intro q
  obtain ⟨q1, q2, q3⟩ := sg_sq σ
  have e : (I * I : ℂ) = -1 := I_mul_I
  have a0 := f.a0
  have o1 := f.once n l' s hs (y s)
  have o2 := f.once n l' s hs (x s)
  have o3 := f.size n l' s hs (U.T n s (x s))
  have k1 := f.size n l' s hs (x s)
  have k2 := f.size n l' s hs (y s)
  set T := U.T n s with hT
  set Z := (1 / 2 : ℂ) • (T * A s - A s * T) (y s) + ((2 * (-(World.sg σ) * (I / 2)) : ℂ) • A s (T (x s)) + (-(World.sg σ) * (I / 2) : ℂ) • (T * A s - A s * T) (x s)) with hZ
  have nX : ‖X (lA A) (mA σ A) x y s‖ ≤ 1 / 2 * a * (‖x s‖ + ‖y s‖) := by
    unfold X lA mA
    simp only [LinearMap.smul_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, nm, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  have nZ : ‖Z‖ ≤ 1 / 2 * q * (‖x s‖ + ‖y s‖) + a * ‖T (x s)‖ := by
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
    rw [norm_smul, norm_smul, norm_smul, norm_mul, nm, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc _ ≤ 1 / 2 * (q * ‖y s‖) + (2 * (1 / 2) * (a * ‖T (x s)‖) + 1 / 2 * (q * ‖x s‖)) := by gcongr
      _ = _ := by ring
  have r : A s (side x y σ s) = X (lA A) (mA σ A) x y s + (World.sg σ * I) • Y (U.T n) (lA A) (mA σ A) x y s - (World.sg σ * (I / 2)) • Z := by
    simp only [hZ, side, X, Y, lA, mA, ← hT, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_add, map_smul, smul_add, smul_sub, smul_smul]
    match_scalars <;> first | ring1 | (linear_combination (World.sg σ * World.sg σ / 2) * e - (1 / 2 : ℂ) * q1)
  have s1 : inner ℂ (side x y σ s) (X (lA A) (mA σ A) x y s + (World.sg σ * I) • Y (U.T n) (lA A) (mA σ A) x y s) = meter U σ A x y n s - inner ℂ (T (x s)) (X (lA A) (mA σ A) x y s) := by
    have b1 : inner ℂ (x s) (T (X (lA A) (mA σ A) x y s)) = inner ℂ (T (x s)) (X (lA A) (mA σ A) x y s) := (h.symT hs _ _).symm
    simp only [side, meter, form, flow, ← hT, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_mul, conj_I, q3, b1]
    linear_combination (-(World.sg σ * World.sg σ) * inner ℂ (y s) (Y (U.T n) (lA A) (mA σ A) x y s)) * e + (inner ℂ (y s) (Y (U.T n) (lA A) (mA σ A) x y s)) * q1
  have t : inner ℂ (side x y σ s) (A s (side x y σ s)) - meter U σ A x y n s = -(inner ℂ (T (x s)) (X (lA A) (mA σ A) x y s) + inner ℂ (side x y σ s) ((World.sg σ * (I / 2)) • Z)) := by
    rw [r, inner_sub_right, s1]; ring
  rw [t, norm_neg]
  have n0 := side_le x y σ s
  have t1 : ‖inner ℂ (T (x s)) (X (lA A) (mA σ A) x y s)‖ ≤ ‖T (x s)‖ * (1 / 2 * a * (‖x s‖ + ‖y s‖)) := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left nX (norm_nonneg _))
  have t2 : ‖inner ℂ (side x y σ s) ((World.sg σ * (I / 2)) • Z)‖ ≤ (‖x s‖ + ‖y s‖) * (1 / 2 * (1 / 2 * q * (‖x s‖ + ‖y s‖) + a * ‖T (x s)‖)) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul n0 ?_ (norm_nonneg _) (by positivity))
    rw [norm_smul, norm_mul, q2, one_mul, show ‖(I / 2 : ℂ)‖ = 1 / 2 by simp]; gcongr
  refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
  ring

#print axioms asked
#print axioms gapA
#print axioms meter_rate
#print axioms meter_step
#print axioms meter_shows
end Unlimited
