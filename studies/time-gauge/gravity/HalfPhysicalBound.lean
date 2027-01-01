import HalfPhysicalHermite

/-!
# Finite one-coordinate approximation in Gaussian norm

Averaging the first n even Hermites, each with value one at the
origin, gives fourth power of the error bounded by 4/n on the unit
vector. This works equally well with a transverse polynomial factor.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Axis
open TorusSpace
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 920000

variable {f : R} {p : P} (hf : B f f = 1) (hp : d f p = 0)

def block (f : R) (p : P) (n : ℕ) := ∑ i ∈ Finset.range n, even f p i

include hf hp

theorem fourth (n : ℕ) :
    ‖embed (even f p n)‖^4 ≤ (4*(n:ℝ)+1) * ‖embed p‖^4 := by
  induction n with
  | zero => simp [even]
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*(n:ℝ)+1)^2)
    calc
      _ = (2*(n:ℝ)+2)^2 * ‖embed (even f p n)‖^4 := by
        have h := congrArg (fun a : ℝ => a^2) (norm_step hf hp n)
        simpa only [mul_pow,← pow_mul] using h
      _ ≤ (2*(n:ℝ)+2)^2 * ((4*(n:ℝ)+1) * ‖embed p‖^4) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ ≤ _ := by
        rw [Nat.cast_succ]
        linear_combination (pow_nonneg (norm_nonneg (embed p)) 4)

theorem block_sq (n : ℕ) :
    ‖embed (block f p n)‖^2 = ∑ i ∈ Finset.range n, ‖embed (even f p i)‖^2 := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    have e : ⟪embed (block f p n),embed (even f p n)⟫_ℂ = 0 := by
      rw [block,map_sum,sum_inner]
      exact Finset.sum_eq_zero fun i hi => (embed_inner _ _).trans
        (orthogonal hf hp (Finset.mem_range.mp hi).ne)
    rw [show block f p (n+1) = block f p n + even f p n from Finset.sum_range_succ _ _,
      map_add,pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e,
      ← pow_two,← pow_two,ih,Finset.sum_range_succ]

theorem block_fourth (n : ℕ) :
    ‖embed (block f p n)‖^4 ≤ 4*(n:ℝ)^3 * ‖embed p‖^4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ))
    (fun i => ‖embed (even f p i)‖ ^ 2)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    ← pow_mul] at h
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul,block_sq hf hp]
  refine h.trans ?_
  calc
    _ ≤ (n:ℝ) * ∑ _i ∈ Finset.range n, 4*(n:ℝ)*‖embed p‖^4 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine Finset.sum_le_sum ?_
      intro i hi
      have h' : (i:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).succ_le
      exact (fourth hf hp i).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

theorem congruent (n : ℕ) : ∃ q, even f p n = p + field f * q := by
  induction n with
  | zero => exact ⟨0,by rw [even,mul_zero,add_zero]⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q + -(odd n)⁻¹ • rise f (even f p n),?_⟩
    rw [difference hf hp n,mul_add,← add_assoc,← hq]

theorem remainder (n : ℕ) : ∃ q, block f p n = (n:ℂ) • p + field f * q := by
  induction n with
  | zero => exact ⟨0,by simp [block]⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := congruent hf hp n
    refine ⟨q+r,?_⟩
    rw [show block f p (n+1) = block f p n + even f p n from Finset.sum_range_succ _ _,
      hq,hr,mul_add,Nat.cast_succ,add_smul,one_smul]
    abel

/-- One direction suffices even with a transverse factor p. -/
theorem approximation {n : ℕ} (hn : 0 < n) :
    ∃ q, (n:ℝ) * ‖embed p - embed (field f * q)‖^4 ≤ 4*‖embed p‖^4 := by
  obtain ⟨r,hr⟩ := remainder hf hp n
  let q := -(n:ℂ)⁻¹ • r
  refine ⟨q,?_⟩
  have h : (n:ℂ) • (embed p - embed (field f * q)) = embed (block f p n) := by
    unfold q
    rw [← map_sub,← map_smul,hr,smul_sub,mul_smul_comm,smul_smul,mul_neg,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),neg_one_smul,sub_neg_eq_add]
  have b := block_fourth hf hp n
  have t : ‖(n:ℂ)‖ = (n:ℝ) := by simp
  rw [← h,norm_smul,t,mul_pow] at b
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^3 by positivity)
  convert b using 1 <;> ring

#print axioms fourth
#print axioms block_sq
#print axioms block_fourth
#print axioms remainder
#print axioms approximation
end ADM.Quantum.HalfFock.Axis
