import Hush

/- **The quanta of one wave.** A wave can hold any number of them, so its energy has no upper limit. In its quiet state the energy is small nevertheless, also after it has acted
   two or three times. The operator a takes one quantum away, and b adds one. -/
namespace Quanta
open Complex Set Fields Hush

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {a b q K : Op E} {A : ℂ} {m : ℝ}

/-- The state q has no quanta. -/
structure Empty (a b q : Op E) : Prop where
  adj : ∀ u v, inner ℂ (a u) v = inner ℂ u (b v)
  ccr : a * b = b * a + 1
  none : a * q = 0
  asks : Asks q

theorem Empty.none' (h : Empty a b q) : q * b = 0 := by
  ext u
  have : ‖q (b u)‖ ^ 2 = 0 := by
    rw [← self]
    have e : inner ℂ (q (b u)) (q (b u)) = inner ℂ (a (q (q (b u)))) u := by rw [h.adj, ← h.asks.sym]
    have z : a (q (q (b u))) = 0 := congrArg (fun R : Op E => R (q (b u))) h.none
    rw [e, z, inner_zero_left, norm_zero]
  simpa using this

/-- One quantum taken from n + 1 of them. -/
theorem Empty.take (h : Empty a b q) (n : ℕ) : a * (b ^ (n + 1) * q) = ((n + 1 : ℕ) : ℂ) • (b ^ n * q) := by
  induction n with
  | zero =>
    calc _ = a * b * q := by noncomm_ring
      _ = b * (a * q) + q := by rw [h.ccr]; noncomm_ring
      _ = _ := by rw [h.none]; simp
  | succ n ih =>
    calc _ = a * b * (b ^ (n + 1) * q) := by rw [pow_succ' b (n + 1)]; noncomm_ring
      _ = b * (a * (b ^ (n + 1) * q)) + b ^ (n + 1) * q := by rw [h.ccr]; noncomm_ring
      _ = _ := by
        rw [ih, mul_smul_comm, ← mul_assoc, ← pow_succ']
        push_cast; module

theorem Empty.norm_sq (h : Empty a b q) (n : ℕ) (u : E) : ‖(b ^ n * q) u‖ ^ 2 = n.factorial * ‖q u‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : inner ℂ ((b ^ (n + 1) * q) u) ((b ^ (n + 1) * q) u) = ((n + 1 : ℕ) : ℂ) * inner ℂ ((b ^ n * q) u) ((b ^ n * q) u) := by
      have e1 : (b ^ (n + 1) * q) u = b ((b ^ n * q) u) := by rw [pow_succ', mul_assoc]; rfl
      calc _ = inner ℂ ((b ^ (n + 1) * q) u) (b ((b ^ n * q) u)) := by rw [e1]
        _ = inner ℂ (a ((b ^ (n + 1) * q) u)) ((b ^ n * q) u) := (h.adj _ _).symm
        _ = inner ℂ ((((n + 1 : ℕ) : ℂ) • (b ^ n * q)) u) ((b ^ n * q) u) := by rw [← h.take n]; rfl
        _ = _ := by rw [LinearMap.smul_apply, inner_smul_left]; simp
    have k := congrArg norm e
    rw [self, norm_mul, self, ih] at k
    rw [k, Nat.factorial_succ]; push_cast
    rw [show ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 by rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring]
    ring

theorem Empty.size (h : Empty a b q) : Bd (b ^ 2 * q) (3 / 2) ∧ Bd (b ^ 4 * q) 5 ∧ Bd (b ^ 6 * q) 27 := by
  have go : ∀ (n : ℕ) (c : ℝ), 0 ≤ c → (n.factorial : ℝ) ≤ c ^ 2 → Bd (b ^ n * q) c := fun n c c0 l u => by
    have k := h.norm_sq n u
    have qu := h.asks.le u
    rw [one_mul] at qu
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [k, mul_pow]
    have := pow_le_pow_left₀ (norm_nonneg _) qu 2
    gcongr
  exact ⟨go 2 _ (by norm_num) (by norm_num [Nat.factorial]), go 4 _ (by norm_num) (by norm_num [Nat.factorial]), go 6 _ (by norm_num) (by norm_num [Nat.factorial])⟩

/-- The energy without its mean, written with the quanta. -/
noncomputable def energyOf (a b : Op E) (A : ℂ) (m : ℝ) : Op E := A • b ^ 2 + (2 * m : ℂ) • (b * a) + (starRingEnd ℂ) A • a ^ 2

theorem Empty.steps (h : Empty a b q) (A : ℂ) (m : ℝ) : energyOf a b A m * q = A • (b ^ 2 * q) ∧ energyOf a b A m * (b ^ 2 * q) = A • (b ^ 4 * q) + (4 * m : ℂ) • (b ^ 2 * q) + (2 * (starRingEnd ℂ) A) • q ∧
    energyOf a b A m * (b ^ 4 * q) = A • (b ^ 6 * q) + (8 * m : ℂ) • (b ^ 4 * q) + (12 * (starRingEnd ℂ) A) • (b ^ 2 * q) := by
  have t1 := h.take 1; have t0 := h.take 0; have t3 := h.take 3; have t2 := h.take 2
  norm_num at t0 t1 t2 t3
  have e0 : a ^ 2 * q = 0 := by rw [sq, mul_assoc, h.none, mul_zero]
  have e2 : a ^ 2 * (b ^ 2 * q) = (2 : ℂ) • q := by rw [sq, mul_assoc, t1, mul_smul_comm, t0]
  have e4 : a ^ 2 * (b ^ 4 * q) = (12 : ℂ) • (b ^ 2 * q) := by rw [sq, mul_assoc, t3, mul_smul_comm, t2, smul_smul]; norm_num
  unfold energyOf
  refine ⟨?_, ?_, ?_⟩
  · rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, e0, mul_assoc b a q, h.none]; simp
  · rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, e2, mul_assoc b a, t1, mul_smul_comm, show b * (b * q) = b ^ 2 * q by noncomm_ring, show b ^ 2 * (b ^ 2 * q) = b ^ 4 * q by noncomm_ring]
    module
  · rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, e4, mul_assoc b a, t3, mul_smul_comm, show b * (b ^ 3 * q) = b ^ 4 * q by noncomm_ring, show b ^ 2 * (b ^ 4 * q) = b ^ 6 * q by noncomm_ring]
    module

/-- **In the quiet state the energy is small**, also when it acts two or three times. -/
theorem Empty.small (h : Empty a b q) (m0 : 0 ≤ m) (Am : ‖A‖ ≤ m) (eK : K = energyOf a b A m) :
    Bd (K * q) (2 * m) ∧ Bd (K * (b ^ 2 * q)) (13 * m) ∧ Bd (K * K * q) (13 * m ^ 2) ∧ Bd (K * K * K * q) (141 * m ^ 3) ∧ q * K * q = 0 := by
  obtain ⟨s2, s4, s6⟩ := h.size
  have s0 := h.asks.le
  obtain ⟨k1, k2, k3⟩ := h.steps A m
  rw [← eK] at k1 k2 k3
  have A0 := norm_nonneg A
  have nA : ‖(starRingEnd ℂ) A‖ = ‖A‖ := RCLike.norm_conj A
  have nm : ‖(m : ℂ)‖ = m := by rw [norm_real, Real.norm_of_nonneg m0]
  have b1 : Bd (K * q) (2 * m) := by rw [k1]; exact (s2.smul A).mono (by nlinarith)
  have b2 : Bd (K * (b ^ 2 * q)) (13 * m) := by
    rw [k2]
    refine (((s4.smul A).add (s2.smul _)).add (s0.smul _)).mono ?_
    rw [norm_mul, norm_mul, nm, nA]; norm_num; linarith
  have b4 : Bd (K * (b ^ 4 * q)) (85 * m) := by
    rw [k3]
    refine (((s6.smul A).add (s4.smul _)).add (s2.smul _)).mono ?_
    rw [norm_mul, norm_mul, nm, nA]; norm_num; linarith
  have e2 : K * K * q = A • (K * (b ^ 2 * q)) := by rw [mul_assoc, k1, mul_smul_comm]
  have e3 : K * K * K * q = A • (A • (K * (b ^ 4 * q)) + (4 * m : ℂ) • (K * (b ^ 2 * q)) + (2 * (starRingEnd ℂ) A) • (K * q)) := by
    have e : K * (K * (b ^ 2 * q)) = A • (K * (b ^ 4 * q)) + (4 * m : ℂ) • (K * (b ^ 2 * q)) + (2 * (starRingEnd ℂ) A) • (K * q) := by
      conv_lhs => rw [k2, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm]
    rw [show K * K * K * q = K * (K * K * q) by noncomm_ring, e2, mul_smul_comm, e]
  refine ⟨b1, b2, ?_, ?_, ?_⟩
  · rw [e2]; exact (b2.smul A).mono (by nlinarith)
  · rw [e3]
    refine ((((b4.smul A).add (b2.smul _)).add (b1.smul _)).smul A).mono ?_
    rw [norm_mul, norm_mul, nm, nA]; norm_num
    have h1 : ‖A‖ * (85 * m) ≤ m * (85 * m) := by gcongr
    have h2 : 2 * ‖A‖ * (2 * m) ≤ 2 * m * (2 * m) := by gcongr
    calc _ ≤ m * (m * (85 * m) + 4 * m * (13 * m) + 2 * m * (2 * m)) := by gcongr
      _ ≤ _ := by nlinarith [pow_nonneg m0 3]
  · rw [mul_assoc, k1, mul_smul_comm, sq, show q * (b * b * q) = q * b * (b * q) by noncomm_ring, h.none', zero_mul, smul_zero]

#print axioms Empty.norm_sq
#print axioms Empty.steps
#print axioms Empty.small
end Quanta
