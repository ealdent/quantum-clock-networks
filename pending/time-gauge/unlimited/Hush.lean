import Budget

/- A wave in its quiet state. Its energy K has no upper bound, but in the quiet state it is small. All that follows needs only this. -/
namespace Hush
open Complex Set Fields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The operator A enlarges a state at most by the factor c. -/
def Bd (A : Op E) (c : ℝ) : Prop := ∀ u, ‖A u‖ ≤ c * ‖u‖

variable {A B O K K' W p q T T' : Op E} {a b c ε δ : ℝ}

theorem Bd.add (h : Bd A a) (k : Bd B b) : Bd (A + B) (a + b) := fun u => (norm_add_le _ _).trans (by linarith [h u, k u])
theorem Bd.sub (h : Bd A a) (k : Bd B b) : Bd (A - B) (a + b) := fun u => (norm_sub_le _ _).trans (by linarith [h u, k u])
theorem Bd.smul (z : ℂ) (h : Bd A a) : Bd (z • A) (‖z‖ * a) := fun u => by
  rw [LinearMap.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h u) (norm_nonneg _)
theorem Bd.mul (a0 : 0 ≤ a) (h : Bd A a) (k : Bd B b) : Bd (A * B) (a * b) := fun u => (h (B u)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (k u) a0)
theorem Bd.mono (h : Bd A a) (l : a ≤ b) : Bd A b := fun u => (h u).trans (mul_le_mul_of_nonneg_right l (norm_nonneg u))

theorem self (v : E) : ‖inner ℂ v v‖ = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp

/-- The order of two symmetric operators does not matter for the bound. -/
theorem Bd.flip (sA : A.IsSymmetric) (sp : p.IsSymmetric) (h : Bd (A * p) a) : Bd (p * A) a := fun u => by
  have h1 : ‖(p * A) u‖ ^ 2 ≤ a * ‖u‖ * ‖(p * A) u‖ := by
    have e : inner ℂ ((p * A) u) ((p * A) u) = inner ℂ u ((A * p) ((p * A) u)) := by
      simp only [Module.End.mul_apply]; rw [sp, sA]
    have := norm_inner_le_norm (𝕜 := ℂ) u ((A * p) ((p * A) u))
    rw [← e, self] at this
    calc _ ≤ _ := this
      _ ≤ ‖u‖ * (a * ‖(p * A) u‖) := mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
      _ = _ := by ring
  rcases (norm_nonneg ((p * A) u)).eq_or_lt with z | z
  · rw [← z]; rcases (norm_nonneg u).eq_or_lt with t | t
    · rw [← t]; simp
    · by_contra c
      have a0 : a < 0 := by by_contra d; push_neg at c d; exact absurd c (not_lt.mpr (by positivity))
      have := (norm_nonneg _).trans (h u)
      nlinarith
  · nlinarith

/-- A yes-or-no question. -/
structure Asks (p : Op E) : Prop where
  sym : p.IsSymmetric
  idem : p * p = p

theorem Asks.le (h : Asks p) : Bd p 1 := fun u => by
  have e : inner ℂ (p u) (p u) = inner ℂ (p u) u := by
    rw [h.sym u (p u), ← Module.End.mul_apply, h.idem, h.sym]
  have := norm_inner_le_norm (𝕜 := ℂ) (p u) u
  rw [← e, self] at this
  rcases (norm_nonneg (p u)).eq_or_lt with z | z
  · rw [← z]; positivity
  · nlinarith

/-- The operator O and the energies on the quiet state. -/
structure Sees (O K K' p : Op E) (c ε δ : ℝ) : Prop where
  zero : Bd (O * p) c
  one : Bd (O * K * p) (c * ε)
  two : Bd (O * K * K * p) (c * ε ^ 2)
  turn : Bd (O * K' * p) (c * (δ * ε))

/-- **The quiet state p of a wave.** K is its energy without the mean, K' the rate of change, and W the same energy with another zero point. -/
structure Quiet (K K' W p : Op E) (ε δ : ℝ) : Prop where
  asks : Asks p
  none : p * K * p = 0
  none' : p * K' * p = 0
  plain : Sees 1 K K' p 1 ε δ
  heavy : Sees W K K' p ε ε δ

/-- What does not commute with the question. -/
theorem Sees.comm (h : Sees O K K' p c ε δ) (P : Sees 1 K K' p 1 ε δ) (P2 : Asks p) (sK : K.IsSymmetric) (sK' : K'.IsSymmetric) (c0 : 0 ≤ c) (ε0 : 0 ≤ ε) :
    Bd (O * (K * p - p * K)) (2 * (c * ε)) ∧ Bd (O * (K * (K * p - p * K) - (K * p - p * K) * K)) (4 * (c * ε ^ 2)) ∧ Bd (O * (K' * p - p * K')) (2 * (c * (δ * ε))) := by
  have f1 : Bd (p * K) ε := Bd.flip sK P2.sym (by simpa using P.one)
  have f2 : Bd (p * (K * K)) (ε ^ 2) := Bd.flip (fun u v => by simp only [Module.End.mul_apply]; rw [sK, sK]) P2.sym (by simpa using P.two)
  have f3 : Bd (p * K') (δ * ε) := Bd.flip sK' P2.sym (by simpa using P.turn)
  have i := P2.idem
  refine ⟨?_, ?_, ?_⟩
  · have e : O * (K * p - p * K) = O * K * p - O * p * (p * K) := by rw [show O * p * (p * K) = O * (p * p) * K by noncomm_ring, i]; noncomm_ring
    rw [e]; exact (h.one.sub (h.zero.mul c0 f1)).mono (by ring_nf; exact le_rfl)
  · have e : O * (K * (K * p - p * K) - (K * p - p * K) * K) = O * K * K * p - (2 : ℂ) • (O * K * p * (p * K)) + O * p * (p * (K * K)) := by
      rw [show O * K * p * (p * K) = O * K * (p * p) * K by noncomm_ring, show O * p * (p * (K * K)) = O * (p * p) * K * K by noncomm_ring, i, two_smul]; noncomm_ring
    rw [e]; exact ((h.two.sub ((h.one.mul (by positivity) f1).smul 2)).add (h.zero.mul c0 f2)).mono (by norm_num; ring_nf; exact le_rfl)
  · have e : O * (K' * p - p * K') = O * K' * p - O * p * (p * K') := by rw [show O * p * (p * K') = O * (p * p) * K' by noncomm_ring, i]; noncomm_ring
    rw [e]; exact (h.turn.sub (h.zero.mul c0 f3)).mono (by ring_nf; exact le_rfl)

/-- The two operators l and m of the question whether the wave has left its quiet state, for the quiet states p and q in the two parts. -/
noncomputable def el (p q : Op E) : Op E := 1 - (1 / 2 : ℂ) • p - (1 / 2 : ℂ) • q
noncomputable def em (p q : Op E) : Op E := (I / 2 : ℂ) • p - (I / 2 : ℂ) • q

theorem away (p q : Op E) : el p q + I • em p q = 1 - p ∧ el p q - I • em p q = 1 - q := by
  have e : (I * (I / 2) : ℂ) = -(1 / 2) := by rw [← mul_div_assoc, I_mul_I]; norm_num
  unfold el em
  constructor <;> rw [smul_sub, smul_smul, smul_smul, e] <;> module

/-- **What a quiet wave can do to its own question** is small, for the state itself and also after the energy W has acted on it. Only the energy of all waves on the state enters. -/
theorem gap_le {κ : ℝ → ℝ} {T T' l m : ℝ → Op E} {x y : ℝ → E} {s : ℝ} (hl : l s = el p q) (hm : m s = em p q) (κ0 : 0 ≤ κ s) (c0 : 0 ≤ c) (ε0 : 0 ≤ ε) (sK : K.IsSymmetric) (sK' : K'.IsSymmetric)
    (hp : Sees O K K' p c ε δ) (hq : Sees O K K' q c ε δ) (P : Sees 1 K K' p 1 ε δ) (Q : Sees 1 K K' q 1 ε δ) (Ap : Asks p) (Aq : Asks q)
    (cK : Commute (T s - K) K) (cp : Commute (T s - K) p) (cq : Commute (T s - K) q) (cp' : Commute (T' s - K') p) (cq' : Commute (T' s - K') q) :
    ‖O (gap κ T T' l m x y s)‖ ≤ c * (κ s * (2 * ε * ‖T s (x s)‖ + ε ^ 2 * (‖x s‖ + ‖y s‖)) + δ * ε * (‖x s‖ + ‖y s‖) + ‖T' s (x s)‖) := by
  obtain ⟨p1, p2, p3⟩ := hp.comm P Ap sK sK' c0 ε0
  obtain ⟨q1, q2, q3⟩ := hq.comm Q Aq sK sK' c0 ε0
  have z : ∀ R r : Op E, Commute (T s - K) R → T s * R - R * T s = K * R - R * K := fun R _ h => by
    have := h.eq
    have e : T s * R - R * T s = K * R - R * K + ((T s - K) * R - R * (T s - K)) := by noncomm_ring
    rw [e, this]; abel
  have z' : ∀ R : Op E, Commute (T' s - K') R → T' s * R - R * T' s = K' * R - R * K' := fun R h => by
    have := h.eq
    have e : T' s * R - R * T' s = K' * R - R * K' + ((T' s - K') * R - R * (T' s - K')) := by noncomm_ring
    rw [e, this]; abel
  have C : ∀ R : Op E, Commute (T s - K) R → Commute (T s - K) (K * R - R * K) := fun R h => (cK.mul_right h).sub_right (h.mul_right cK)
  have cl : Commute (T s - K) (l s) := by rw [hl]; exact ((Commute.one_right _).sub_right (cp.smul_right _)).sub_right (cq.smul_right _)
  have cm : Commute (T s - K) (m s) := by rw [hm]; exact (cp.smul_right _).sub_right (cq.smul_right _)
  have cl' : Commute (T' s - K') (l s) := by rw [hl]; exact ((Commute.one_right _).sub_right (cp'.smul_right _)).sub_right (cq'.smul_right _)
  have cm' : Commute (T' s - K') (m s) := by rw [hm]; exact (cp'.smul_right _).sub_right (cq'.smul_right _)
  have n2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have nI : ‖(I / 2 : ℂ)‖ = 1 / 2 := by simp
  -- the bounds for l and m
  have L1 : Bd (O * (K * l s - l s * K)) (2 * (c * ε)) := by
    have e : O * (K * l s - l s * K) = -((1 / 2 : ℂ) • (O * (K * p - p * K)) + (1 / 2 : ℂ) • (O * (K * q - q * K))) := by
      rw [hl, el]; simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    rw [e, ← neg_one_smul ℂ]
    exact (((p1.smul _).add (q1.smul _)).smul _).mono (by rw [n2, norm_neg, norm_one]; ring_nf; exact le_rfl)
  have L2 : Bd (O * (K * (K * l s - l s * K) - (K * l s - l s * K) * K)) (4 * (c * ε ^ 2)) := by
    have e : O * (K * (K * l s - l s * K) - (K * l s - l s * K) * K) = -((1 / 2 : ℂ) • (O * (K * (K * p - p * K) - (K * p - p * K) * K)) + (1 / 2 : ℂ) • (O * (K * (K * q - q * K) - (K * q - q * K) * K))) := by
      rw [hl, el]; simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    rw [e, ← neg_one_smul ℂ]
    exact (((p2.smul _).add (q2.smul _)).smul _).mono (by rw [n2, norm_neg, norm_one]; ring_nf; exact le_rfl)
  have M2 : Bd (O * (K * (K * m s - m s * K) - (K * m s - m s * K) * K)) (4 * (c * ε ^ 2)) := by
    have e : O * (K * (K * m s - m s * K) - (K * m s - m s * K) * K) = (I / 2 : ℂ) • (O * (K * (K * p - p * K) - (K * p - p * K) * K)) - (I / 2 : ℂ) • (O * (K * (K * q - q * K) - (K * q - q * K) * K)) := by
      rw [hm, em]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    rw [e]; exact ((p2.smul _).sub (q2.smul _)).mono (by rw [nI]; ring_nf; exact le_rfl)
  have L3 : Bd (O * (K' * l s - l s * K')) (2 * (c * (δ * ε))) := by
    have e : O * (K' * l s - l s * K') = -((1 / 2 : ℂ) • (O * (K' * p - p * K')) + (1 / 2 : ℂ) • (O * (K' * q - q * K'))) := by
      rw [hl, el]; simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    rw [e, ← neg_one_smul ℂ]
    exact (((p3.smul _).add (q3.smul _)).smul _).mono (by rw [n2, norm_neg, norm_one]; ring_nf; exact le_rfl)
  have M3 : Bd (O * (K' * m s - m s * K')) (2 * (c * (δ * ε))) := by
    have e : O * (K' * m s - m s * K') = (I / 2 : ℂ) • (O * (K' * p - p * K')) - (I / 2 : ℂ) • (O * (K' * q - q * K')) := by
      rw [hm, em]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    rw [e]; exact ((p3.smul _).sub (q3.smul _)).mono (by rw [nI]; ring_nf; exact le_rfl)
  have M0 : Bd (O * m s) c := by
    have e : O * m s = (I / 2 : ℂ) • (O * p) - (I / 2 : ℂ) • (O * q) := by rw [hm, em]; simp only [mul_sub, mul_smul_comm]
    rw [e]; exact ((hp.zero.smul _).sub (hq.zero.smul _)).mono (by rw [nI]; ring_nf; exact le_rfl)
  -- the gap, written with the energy of this wave alone
  have e : O (gap κ T T' l m x y s) = -(κ s : ℂ) • (O * (K * l s - l s * K)) (T s (x s)) - (κ s / 4 : ℂ) • (O * (K * (K * l s - l s * K) - (K * l s - l s * K) * K)) (x s)
      + (O * m s) (T' s (x s)) + (1 / 2 : ℂ) • (O * (K' * m s - m s * K')) (x s) + (κ s / 4 : ℂ) • (O * (K * (K * m s - m s * K) - (K * m s - m s * K) * K)) (y s) + (1 / 2 : ℂ) • (O * (K' * l s - l s * K')) (y s) := by
    rw [← z' _ cl', ← z' _ cm', ← z _ 0 (C _ cl), ← z _ 0 (C _ cm), ← z _ 0 cl, ← z _ 0 cm]
    simp only [gap, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_add, map_sub, map_smul]
    module
  have nκ : ‖(κ s : ℂ)‖ = κ s := by rw [norm_real, Real.norm_of_nonneg κ0]
  have n4 : ‖(κ s / 4 : ℂ)‖ = κ s / 4 := by rw [norm_div, nκ]; norm_num
  have t1 := L1 (T s (x s)); have t2 := L2 (x s); have t3 := M0 (T' s (x s)); have t4 := M3 (x s); have t5 := M2 (y s); have t6 := L3 (y s)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl).trans ?_)
  simp only [norm_smul, norm_neg, nκ, n4, n2]
  calc _ ≤ κ s * (2 * (c * ε) * ‖T s (x s)‖) + κ s / 4 * (4 * (c * ε ^ 2) * ‖x s‖) + c * ‖T' s (x s)‖ + 1 / 2 * (2 * (c * (δ * ε)) * ‖x s‖) + κ s / 4 * (4 * (c * ε ^ 2) * ‖y s‖) + 1 / 2 * (2 * (c * (δ * ε)) * ‖y s‖) := by gcongr
    _ = _ := by ring

/-- **How far a wave has left its quiet state**, read off from the two companions. -/
theorem left_le {T l m : ℝ → Op E} {x y : ℝ → E} {s : ℝ} (hl : l s = el p q) (hm : m s = em p q) (ε0 : 0 ≤ ε) (sK : K.IsSymmetric) (sK' : K'.IsSymmetric)
    (P : Sees 1 K K' p 1 ε δ) (Q : Sees 1 K K' q 1 ε δ) (Ap : Asks p) (Aq : Asks q) (cp : Commute (T s - K) p) (cq : Commute (T s - K) q) :
    ‖(1 - p) (x s + I • y s)‖ ≤ ‖X l m x y s‖ + ‖Y T l m x y s‖ + ‖T s (x s)‖ + ε * (‖x s‖ + ‖y s‖) ∧
      ‖(1 - q) (x s - I • y s)‖ ≤ ‖X l m x y s‖ + ‖Y T l m x y s‖ + ‖T s (x s)‖ + ε * (‖x s‖ + ‖y s‖) := by
  obtain ⟨p1, -, -⟩ := P.comm P Ap sK sK' zero_le_one ε0
  obtain ⟨q1, -, -⟩ := Q.comm Q Aq sK sK' zero_le_one ε0
  rw [one_mul] at p1 q1
  have z : ∀ R : Op E, Commute (T s - K) R → T s * R - R * T s = K * R - R * K := fun R h => by
    have := h.eq
    have e : T s * R - R * T s = K * R - R * K + ((T s - K) * R - R * (T s - K)) := by noncomm_ring
    rw [e, this]; abel
  have n2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have nI : ‖(I / 2 : ℂ)‖ = 1 / 2 := by simp
  have L1 : Bd (T s * l s - l s * T s) (2 * ε) := by
    have e : T s * l s - l s * T s = -((1 / 2 : ℂ) • (K * p - p * K) + (1 / 2 : ℂ) • (K * q - q * K)) := by
      rw [← z p cp, ← z q cq, hl, el]; simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    rw [e, ← neg_one_smul ℂ]
    exact (((p1.smul _).add (q1.smul _)).smul _).mono (by rw [n2, norm_neg, norm_one]; ring_nf; exact le_rfl)
  have M1 : Bd (T s * m s - m s * T s) (2 * ε) := by
    have e : T s * m s - m s * T s = (I / 2 : ℂ) • (K * p - p * K) - (I / 2 : ℂ) • (K * q - q * K) := by
      rw [← z p cp, ← z q cq, hm, em]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    rw [e]; exact ((p1.smul _).sub (q1.smul _)).mono (by rw [nI]; ring_nf; exact le_rfl)
  have M0 : Bd (m s) 1 := by
    rw [hm, em]; exact ((Ap.le.smul _).sub (Aq.le.smul _)).mono (by rw [nI]; norm_num)
  obtain ⟨a1, a2⟩ := away p q
  set Z := (T s * l s - l s * T s) (y s) + (m s * T s + T s * m s) (x s) with hZ
  have nZ : ‖Z‖ ≤ 2 * ε * ‖y s‖ + 2 * ‖T s (x s)‖ + 2 * ε * ‖x s‖ := by
    have e : Z = (T s * l s - l s * T s) (y s) + (2 : ℂ) • m s (T s (x s)) + (T s * m s - m s * T s) (x s) := by
      rw [hZ]; simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply]; module
    have t := M0 (T s (x s))
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (L1 _) ?_)) (M1 _))
    rw [norm_smul]; norm_num; linarith
  have f := found (T := T) (l := l) (m := m) (x := x) (y := y) s
  have f' : X l m x y s - I • Y T l m x y s = (l s - I • m s) (x s - I • y s) - (I / 2 : ℂ) • Z := by
    rw [hZ]
    simp only [X, Y, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    have e : (I * I : ℂ) = -1 := I_mul_I
    rw [e]; module
  rw [← hZ, hl, hm, a1] at f
  rw [hl, hm, a2] at f'
  have nIY : ‖I • Y T l m x y s‖ = ‖Y T l m x y s‖ := by rw [norm_smul, norm_I, one_mul]
  have nIZ : ‖(I / 2 : ℂ) • Z‖ ≤ ‖T s (x s)‖ + ε * (‖x s‖ + ‖y s‖) := by rw [norm_smul, nI]; linarith
  constructor
  · have e : (1 - p) (x s + I • y s) = X l m x y s + I • Y T l m x y s - (I / 2 : ℂ) • Z := by rw [f]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (X l m x y s) (I • Y T l m x y s)
    rw [nIY] at this; linarith
  · have e : (1 - q) (x s - I • y s) = X l m x y s - I • Y T l m x y s + (I / 2 : ℂ) • Z := by rw [f']; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (X l m x y s) (I • Y T l m x y s)
    rw [nIY] at this; linarith

/-- **Many quiet waves on one state.** Each of them alone takes the state out of the quiet state of that wave, so the parts are at right angles to each other,
    except for waves that have left their quiet states already. -/
theorem many {ι : Type*} [DecidableEq ι] (F : Finset ι) {A p : ι → Op E} {a : ι → ℝ} (g : E) (a0 : ∀ i ∈ F, 0 ≤ a i) (asks : ∀ i ∈ F, Asks (p i)) (none : ∀ i ∈ F, p i * A i * p i = 0) (le : ∀ i ∈ F, Bd (A i * p i) (a i))
    (Ap : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Commute (A i) (p j)) (pp : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Commute (p i) (p j)) :
    ‖∑ i ∈ F, (A i * p i) g‖ ≤ Real.sqrt (∑ i ∈ F, a i ^ 2) * ‖g‖ + ∑ i ∈ F, a i * ‖(1 - p i) g‖ := by
  have cross : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ‖inner ℂ ((A i * p i) g) ((A j * p j) g)‖ ≤ a i * ‖(1 - p i) g‖ * (a j * ‖(1 - p j) g‖) := fun i hi j hj ne => by
    have q : ∀ i ∈ F, (1 - p i) * (A i * p i) = A i * p i := fun i hi => by rw [sub_mul, one_mul, ← mul_assoc, none i hi, sub_zero]
    have sq : ∀ i ∈ F, (1 - p i).IsSymmetric := fun i hi u v => by simp only [LinearMap.sub_apply, Module.End.one_apply, inner_sub_left, inner_sub_right, (asks i hi).sym u v]
    have c : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → (1 - p i) * (A j * p j) = A j * p j * (1 - p i) := fun i hi j hj ne => by
      have h1 := (Ap j hj i hi ne.symm).eq
      have h2 := (pp i hi j hj ne).eq
      calc _ = A j * p j - p i * A j * p j := by noncomm_ring
        _ = A j * p j - A j * (p i * p j) := by rw [← h1]; noncomm_ring
        _ = _ := by rw [h2]; noncomm_ring
    have e : inner ℂ ((A i * p i) g) ((A j * p j) g) = inner ℂ ((A i * p i) ((1 - p j) g)) ((A j * p j) ((1 - p i) g)) := by
      calc _ = inner ℂ (((1 - p i) * (A i * p i)) g) ((A j * p j) g) := by rw [q i hi]
        _ = inner ℂ ((A i * p i) g) (((1 - p i) * (A j * p j)) g) := by simp only [Module.End.mul_apply]; rw [sq i hi]
        _ = inner ℂ ((A i * p i) g) (((1 - p j) * (A j * p j)) ((1 - p i) g)) := by rw [c i hi j hj ne, q j hj]; rfl
        _ = inner ℂ (((1 - p j) * (A i * p i)) g) ((A j * p j) ((1 - p i) g)) := by simp only [Module.End.mul_apply]; rw [sq j hj]
        _ = _ := by rw [c j hj i hi ne.symm]; rfl
    rw [e]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul (le i hi _) (le j hj _) (norm_nonneg _) (mul_nonneg (a0 i hi) (norm_nonneg _))).trans (le_of_eq ?_))
    ring
  set B := ∑ i ∈ F, a i * ‖(1 - p i) g‖ with hB
  have B0 : 0 ≤ B := Finset.sum_nonneg fun i hi => mul_nonneg (a0 i hi) (norm_nonneg _)
  have key : ‖∑ i ∈ F, (A i * p i) g‖ ^ 2 ≤ (∑ i ∈ F, a i ^ 2) * ‖g‖ ^ 2 + B ^ 2 := by
    rw [← self, sum_inner]
    calc _ ≤ ∑ i ∈ F, ∑ j ∈ F, ((if i = j then a i ^ 2 * ‖g‖ ^ 2 else 0) + a i * ‖(1 - p i) g‖ * (a j * ‖(1 - p j) g‖)) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [inner_sum]
          refine norm_sum_le_of_le _ fun j hj => ?_
          have pos : 0 ≤ a i * ‖(1 - p i) g‖ * (a j * ‖(1 - p j) g‖) := mul_nonneg (mul_nonneg (a0 i hi) (norm_nonneg _)) (mul_nonneg (a0 j hj) (norm_nonneg _))
          rcases eq_or_ne i j with e | ne
          · subst e
            rw [if_pos rfl, self]
            have := pow_le_pow_left₀ (norm_nonneg _) (le i hi g) 2
            rw [mul_pow] at this; linarith
          · rw [if_neg ne, zero_add]; exact cross i hi j hj ne
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i hi => by rw [Finset.sum_ite_eq, if_pos hi]
        · rw [sq B, hB, Finset.sum_mul_sum]
  have s0 : 0 ≤ ∑ i ∈ F, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have := Real.sq_sqrt s0
  have h1 : 0 ≤ Real.sqrt (∑ i ∈ F, a i ^ 2) * ‖g‖ * B := by positivity
  nlinarith [key]

#print axioms gap_le
#print axioms left_le
#print axioms many
end Hush
