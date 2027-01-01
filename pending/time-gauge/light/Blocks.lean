import Wavecourse
import Coursetime

/- **A wave with any number of quanta as a dial with exclusive marks.** The numbers of quanta are divided into blocks of neighbours. A block has `L` numbers, beginning with `c`, and `L` marks. An answer names a block and a mark. All answers exclude each other (`exclusive`, `strangers`), and the marks of a block together see everything that the state has on it (`whole`, `together`). `full_round` says the same for all angles of a full round, for any finite list of numbers. -/
namespace Blocks
open ContinuousLinearMap MeasureTheory
open OneTime (turn turn_norm turn_add)
open Wavedial (turn_conj turn_zero turn_round turn_pow)
open scoped ComplexConjugate InnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The numbers of quanta of the block that begins with `c`. -/
def block (c L : ℕ) : Finset ℕ := Finset.Ico c (c + L)

/-- The angle of the mark `b`: the `b`-th part of a full round, if there are `L` marks. -/
noncomputable def angle (L b : ℕ) : ℝ := b * (2 * Real.pi / L)

/-- **The answer "block `c`, mark `b`"** as a state of the wave. -/
noncomputable def mark (c L b n : ℕ) : ℂ := if n ∈ block c L then (((√(L : ℝ))⁻¹ : ℝ) : ℂ) * turn (-(n * angle L b)) else 0

/-- **The state in which the rest of the world is left** if the wave gives the answer "block `c`, mark `b`". Its square is the chance of this answer. -/
noncomputable def left (c L : ℕ) (φ : ℕ → W) (b : ℕ) : W := ∑ n ∈ block c L, conj (mark c L b n) • φ n

/-- The same state without the factor for the chance of a mark, at any angle of the dial. -/
noncomputable def view (c L : ℕ) (φ : ℕ → W) (θ : ℝ) : W := ∑ n ∈ block c L, turn (n * θ) • φ n

theorem left_view (c L : ℕ) (φ : ℕ → W) (b : ℕ) : left c L φ b = (((√(L : ℝ))⁻¹ : ℝ) : ℂ) • view c L φ (angle L b) := by
  rw [left, view, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [mark, if_pos hn, map_mul, Complex.conj_ofReal, turn_conj, neg_neg, smul_smul]

/-- After `L` marks the dial is back. -/
theorem turn_back {L : ℕ} (L0 : L ≠ 0) (b : ℕ) : turn (L * angle L b) = 1 := by
  have l : (L : ℝ) ≠ 0 := by exact_mod_cast L0
  rw [show (L : ℝ) * angle L b = b * (2 * Real.pi) by rw [angle]; field_simp]
  exact turn_round b

/-- The phases of all marks add up to zero, unless the two numbers are the same. -/
theorem all_marks {L : ℕ} {c n m : ℕ} (hn : n ∈ block c L) (hm : m ∈ block c L) : ∑ b ∈ Finset.range L, turn (((n : ℝ) - m) * angle L b) = if n = m then (L : ℂ) else 0 := by
  obtain ⟨n1, n2⟩ := Finset.mem_Ico.mp hn
  obtain ⟨m1, m2⟩ := Finset.mem_Ico.mp hm
  have L0 : L ≠ 0 := by omega
  have l : (L : ℝ) ≠ 0 := by exact_mod_cast L0
  split_ifs with e
  · subst e
    simp [turn_zero]
  set x := ((n : ℝ) - m) * (2 * Real.pi / L) with hx
  have z1 : turn x ≠ 1 := fun h => by
    rw [turn, Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have q : (x : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero (hk.trans ?_)
      push_cast
      ring
    have r : x = k * (2 * Real.pi) := by exact_mod_cast q
    have s : (n : ℝ) - m = k * L := by
      have p := Real.pi_ne_zero
      rw [hx] at r
      field_simp at r
      linarith
    have s' : (n : ℤ) - m = k * L := by exact_mod_cast s
    have a : |(n : ℤ) - m| < L := by rw [abs_lt]; constructor <;> omega
    rw [s', abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ L)] at a
    have L1 : (0 : ℤ) < L := by positivity
    have : |k| < 1 := by nlinarith
    rw [Int.abs_lt_one_iff] at this
    rw [this, zero_mul] at s'
    exact e (by omega)
  have g := geom_sum_eq z1 L
  have top : turn x ^ L = 1 := by
    rw [turn_pow, turn, Complex.exp_eq_one_iff]
    refine ⟨(n : ℤ) - m, ?_⟩
    rw [show (L : ℝ) * x = ((n : ℝ) - m) * (2 * Real.pi) by rw [hx]; field_simp]
    push_cast
    ring
  rw [top, sub_self, zero_div] at g
  rw [← g]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [turn_pow, hx, angle]
  congr 1
  ring

/-- **The marks of a block exclude each other**: states of the wave of length one, each two at right angles. -/
theorem exclusive {c L b b' : ℕ} (hb : b < L) (hb' : b' < L) : ∑ n ∈ block c L, conj (mark c L b n) * mark c L b' n = if b = b' then 1 else 0 := by
  have L0 : L ≠ 0 := by omega
  have l : (0 : ℝ) < L := by positivity
  have s : (((√(L : ℝ))⁻¹ : ℝ) : ℂ) * (((√(L : ℝ))⁻¹ : ℝ) : ℂ) = ((L : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt l.le]
    push_cast
    rfl
  have e : ∀ n ∈ block c L, conj (mark c L b n) * mark c L b' n = (L : ℂ)⁻¹ * turn (((b : ℝ) - b') * angle L n) := fun n hn => by
    rw [mark, mark, if_pos hn, if_pos hn, map_mul, Complex.conj_ofReal, turn_conj, mul_mul_mul_comm, s, ← turn_add]
    congr 2
    rw [angle, angle, angle]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  have shift : ∑ n ∈ block c L, turn (((b : ℝ) - b') * angle L n) = turn (((b : ℝ) - b') * angle L c) * ∑ k ∈ Finset.range L, turn (((b : ℝ) - b') * angle L k) := by
    rw [block, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← turn_add]
    congr 1
    rw [angle, angle, angle]
    push_cast
    ring
  rw [shift, all_marks (c := 0) (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩) (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩)]
  split_ifs with h
  · subst h
    rw [sub_self, zero_mul, turn_zero, one_mul, inv_mul_cancel₀ (by exact_mod_cast L0)]
  · rw [mul_zero, mul_zero]

/-- **Answers of blocks without a common number exclude each other as well.** -/
theorem strangers {c c' L L' : ℕ} (apart : Disjoint (block c L) (block c' L')) (b b' n : ℕ) : conj (mark c L b n) * mark c' L' b' n = 0 := by
  by_cases h : n ∈ block c L
  · rw [mark, mark, if_neg (Finset.disjoint_left.mp apart h), mul_zero]
  · rw [mark, if_neg h, map_zero, zero_mul]

/-- **The marks of a block together see everything on it.** -/
theorem together (c L : ℕ) (φ χ : ℕ → W) : ∑ b ∈ Finset.range L, ⟪left c L φ b, left c L χ b⟫_ℂ = ∑ n ∈ block c L, ⟪φ n, χ n⟫_ℂ := by
  have l0 : (0 : ℝ) ≤ L := by positivity
  have s : (((√(L : ℝ))⁻¹ : ℝ) : ℂ) * (((√(L : ℝ))⁻¹ : ℝ) : ℂ) = ((L : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt l0]
    push_cast
    rfl
  have e : ∀ b, ⟪left c L φ b, left c L χ b⟫_ℂ = (L : ℂ)⁻¹ * ∑ n ∈ block c L, ∑ m ∈ block c L, turn (((m : ℝ) - n) * angle L b) * ⟪φ n, χ m⟫_ℂ := fun b => by
    rw [left_view, left_view, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, s, view, view, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_left, inner_smul_right, turn_conj, ← mul_assoc, ← turn_add]
    congr 2
    ring
  simp only [e]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun m hm => by rw [← Finset.sum_mul, all_marks hm hn], Finset.sum_eq_single n (fun m _ ne => by rw [if_neg ne, zero_mul]) fun h => absurd hn h, if_pos rfl, ← mul_assoc]
  have L0 : (L : ℂ) ≠ 0 := by
    have := Finset.mem_Ico.mp hn
    exact_mod_cast (by omega : L ≠ 0)
  rw [inv_mul_cancel₀ L0, one_mul]

/-- **Nothing is left out**: the chances of all marks of a block together are the chance that the number of quanta lies in it. -/
theorem whole (c L : ℕ) (φ : ℕ → W) : ∑ b ∈ Finset.range L, ‖left c L φ b‖ ^ 2 = ∑ n ∈ block c L, ‖φ n‖ ^ 2 := by
  have k := together c L φ φ
  simp only [inner_self_eq_norm_sq_to_K] at k
  exact_mod_cast k

/-- A full round of any other phase than the phase zero adds up to zero. -/
theorem phase_round {f : ℝ} (f0 : 0 < f) (n m : ℕ) : ∫ s in (0 : ℝ)..2 * Real.pi / f, turn (((n : ℝ) - m) * (f * s)) = if n = m then ((2 * Real.pi / f : ℝ) : ℂ) else 0 := by
  split_ifs with e
  · subst e
    simp [turn_zero]
  have ne : ((n : ℝ) - m) * f ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast e)) f0.ne'
  set x : ℂ := (((n : ℝ) - m) * f : ℝ) * Complex.I with hx
  have c0 : x ≠ 0 := mul_ne_zero (by exact_mod_cast ne) Complex.I_ne_zero
  have g : ∀ s : ℝ, turn (((n : ℝ) - m) * (f * s)) = Complex.exp (x * s) := fun s => by
    rw [turn, hx]
    congr 1
    push_cast
    ring
  have d : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (x * s) / x) (Complex.exp (x * s)) s := fun s => by
    have k : HasDerivAt (fun s : ℝ => x * (s : ℂ)) x s := by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul x
    refine (k.cexp.div_const x).congr_deriv ?_
    field_simp
  simp only [g]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have top : Complex.exp (x * (2 * Real.pi / f : ℝ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨(n : ℤ) - m, ?_⟩
    have f1 : (f : ℂ) ≠ 0 := by exact_mod_cast f0.ne'
    rw [hx]
    push_cast
    field_simp
  rw [top]
  simp

theorem wave_cont (S : Finset ℕ) (v : ℕ → W) (f : ℝ) : Continuous fun s : ℝ => ∑ n ∈ S, turn (n * (f * s)) • v n := by
  unfold turn
  fun_prop

/-- **All angles of a full round together** see the squares of all parts. -/
theorem full_round {f : ℝ} (f0 : 0 < f) (S : Finset ℕ) (v : ℕ → W) : ∫ s in (0 : ℝ)..2 * Real.pi / f, ‖∑ n ∈ S, turn (n * (f * s)) • v n‖ ^ 2 = 2 * Real.pi / f * ∑ n ∈ S, ‖v n‖ ^ 2 := by
  have e : ∀ s : ℝ, ((‖∑ n ∈ S, turn (n * (f * s)) • v n‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ S, ∑ m ∈ S, turn (((m : ℝ) - n) * (f * s)) * ⟪v n, v m⟫_ℂ := fun s => by
    have k := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ n ∈ S, turn (n * (f * s)) • v n)
    rw [Complex.ofReal_pow]
    refine k.symm.trans ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_left, inner_smul_right, turn_conj, ← mul_assoc, ← turn_add]
    congr 2
    ring
  have tc : ∀ n m : ℕ, Continuous fun s : ℝ => turn (((m : ℝ) - n) * (f * s)) * ⟪v n, v m⟫_ℂ := fun n m => by
    unfold turn
    fun_prop
  have c : ((∫ s in (0 : ℝ)..2 * Real.pi / f, ‖∑ n ∈ S, turn (n * (f * s)) • v n‖ ^ 2 : ℝ) : ℂ) = ((2 * Real.pi / f * ∑ n ∈ S, ‖v n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [e]
    rw [intervalIntegral.integral_finset_sum fun n _ => (continuous_finset_sum S fun m _ => tc n m).intervalIntegrable _ _]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finset_sum fun m _ => (tc n m).intervalIntegrable _ _]
    simp only [intervalIntegral.integral_mul_const, phase_round f0]
    rw [Finset.sum_eq_single n (fun m _ ne => by rw [if_neg ne, zero_mul]) fun h => absurd hn h, if_pos rfl, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  exact_mod_cast c

#print axioms left_view
#print axioms turn_back
#print axioms all_marks
#print axioms exclusive
#print axioms strangers
#print axioms together
#print axioms whole
#print axioms phase_round
#print axioms wave_cont
#print axioms full_round
end Blocks
