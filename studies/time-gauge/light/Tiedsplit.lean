import Clocksagree
import Openstates
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/- **One wave seen as two.** Take a state of one wave and the rest of the world with one exact energy. Share the quanta of this wave between two waves of the same frequency, each quantum with the chance `c ^ 2` for the first wave and `s ^ 2` for the second one. The result is a state of two waves and the rest with the same exact energy, in which the two waves act on the rest by `c` times and `s` times the old quantity (`split_both`). The means of the numbers of quanta are shared in the same way (`split_first`, `split_second`). So the two-wave theorems of `Clocksagree` speak about states that exist (`there_are`, `tied_clocks`). -/
namespace Tiedsplit
open ContinuousLinearMap Blocks Blockforce Anyrest Commonhands Clocksagree
open OneTime (turn)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The amplitude to find `m` of `m + n` quanta in the first wave and `n` in the second one, if each quantum goes to the first wave with the amplitude `c` and to the second one with the amplitude `s`. -/
noncomputable def share (c s : ℝ) (m n : ℕ) : ℝ := √((m + n).choose m : ℝ) * c ^ m * s ^ n

/-- The state of two waves and the rest that shares the quanta of one wave. -/
noncomputable def split (c s : ℝ) (χ : ℕ → W) (m n : ℕ) : W := ((share c s m n : ℝ) : ℂ) • χ (m + n)

theorem root_first (m n : ℕ) : √((m : ℝ) + 1) * √((m + 1 + n).choose (m + 1) : ℝ) = √((m : ℝ) + n + 1) * √((m + n).choose m : ℝ) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  have h : (m + n + 1) * (m + n).choose m = (m + n + 1).choose (m + 1) * (m + 1) := Nat.succ_mul_choose_eq (m + n) m
  have h' : ((m + n + 1 : ℕ) : ℝ) * ((m + n).choose m : ℝ) = ((m + n + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [show m + 1 + n = m + n + 1 by omega]
  push_cast at h'
  linarith

theorem root_second (m n : ℕ) : √((n : ℝ) + 1) * √((m + (n + 1)).choose m : ℝ) = √((m : ℝ) + n + 1) * √((m + n).choose m : ℝ) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  have h := Nat.choose_mul_succ_eq (m + n) m
  rw [show m + n + 1 - m = n + 1 by omega] at h
  have h' : ((m + n).choose m : ℝ) * ((m + n + 1 : ℕ) : ℝ) = ((m + n + 1).choose m : ℝ) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [show m + (n + 1) = m + n + 1 by omega]
  push_cast at h'
  linarith

/-- One quantum more in the first wave. -/
theorem share_first (c s : ℝ) (m n : ℕ) : √((m : ℝ) + 1) * share c s (m + 1) n = c * (√((m : ℝ) + n + 1) * share c s m n) := by
  unfold share
  calc √((m : ℝ) + 1) * (√((m + 1 + n).choose (m + 1) : ℝ) * c ^ (m + 1) * s ^ n) = (√((m : ℝ) + 1) * √((m + 1 + n).choose (m + 1) : ℝ)) * (c * (c ^ m * s ^ n)) := by ring
    _ = _ := by rw [root_first]; ring

/-- One quantum more in the second wave. -/
theorem share_second (c s : ℝ) (m n : ℕ) : √((n : ℝ) + 1) * share c s m (n + 1) = s * (√((m : ℝ) + n + 1) * share c s m n) := by
  unfold share
  calc √((n : ℝ) + 1) * (√((m + (n + 1)).choose m : ℝ) * c ^ m * s ^ (n + 1)) = (√((n : ℝ) + 1) * √((m + (n + 1)).choose m : ℝ)) * (s * (c ^ m * s ^ n)) := by ring
    _ = _ := by rw [root_second]; ring

/-- One quantum more, in either wave. -/
theorem share_up {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (m n : ℕ) : √((m : ℝ) + 1) * (c * share c s (m + 1) n) + √((n : ℝ) + 1) * (s * share c s m (n + 1)) = √((m : ℝ) + n + 1) * share c s m n := by
  linear_combination c * share_first c s m n + s * share_second c s m n + (√((m : ℝ) + n + 1) * share c s m n) * hcs

theorem down_first (c s : ℝ) (m n : ℕ) : √(m : ℝ) * (c * share c s (m - 1) n) * √((m : ℝ) + n) = m * share c s m n := by
  rcases m with _ | m
  · simp
  · have h := share_first c s m n
    have r := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
    rw [Nat.add_sub_cancel]
    push_cast
    rw [show (m : ℝ) + 1 + n = m + n + 1 by ring]
    linear_combination (-√((m : ℝ) + 1)) * h + share c s (m + 1) n * r

theorem down_second (c s : ℝ) (m n : ℕ) : √(n : ℝ) * (s * share c s m (n - 1)) * √((m : ℝ) + n) = n * share c s m n := by
  rcases n with _ | n
  · simp
  · have h := share_second c s m n
    have r := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    rw [Nat.add_sub_cancel]
    push_cast
    rw [show (m : ℝ) + (n + 1) = m + n + 1 by ring]
    linear_combination (-√((n : ℝ) + 1)) * h + share c s m (n + 1) * r

/-- One quantum less, in either wave. -/
theorem share_down (c s : ℝ) (m n : ℕ) : √(m : ℝ) * (c * share c s (m - 1) n) + √(n : ℝ) * (s * share c s m (n - 1)) = √((m : ℝ) + n) * share c s m n := by
  rcases Nat.eq_zero_or_pos (m + n) with h | h
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp
  · have pos : (0 : ℝ) < (m : ℝ) + n := by exact_mod_cast h
    have r := Real.mul_self_sqrt pos.le
    refine mul_right_cancel₀ (Real.sqrt_pos.mpr pos).ne' ?_
    linear_combination down_first c s m n + down_second c s m n - share c s m n * r

/-- All the chances to share `N` quanta add up to one. -/
theorem share_sum {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (N : ℕ) : ∑ p ∈ Finset.antidiagonal N, share c s p.1 p.2 ^ 2 = 1 := by
  have h := (Commute.all (c ^ 2) (s ^ 2)).add_pow' N
  rw [hcs, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [share, Finset.mem_antidiagonal.mp hp, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), nsmul_eq_mul]
  ring

/-- Of `N` quanta the first wave gets `c ^ 2 N` in the mean. -/
theorem share_mean {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (N : ℕ) : ∑ p ∈ Finset.antidiagonal N, (p.1 : ℝ) * share c s p.1 p.2 ^ 2 = c ^ 2 * N := by
  rcases N with _ | N
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ]
    have each : ∀ p ∈ Finset.antidiagonal N, (((p.1 + 1 : ℕ) : ℝ)) * share c s (p.1 + 1) p.2 ^ 2 = c ^ 2 * ((N : ℝ) + 1) * share c s p.1 p.2 ^ 2 := fun p hp => by
      have e := share_first c s p.1 p.2
      have eN : (p.1 : ℝ) + p.2 = N := by exact_mod_cast Finset.mem_antidiagonal.mp hp
      rw [eN] at e
      have r1 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) + 1)
      have r2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
      have e2 : (√((p.1 : ℝ) + 1) * share c s (p.1 + 1) p.2) ^ 2 = (c * (√((N : ℝ) + 1) * share c s p.1 p.2)) ^ 2 := by rw [e]
      rw [mul_pow, mul_pow, mul_pow, r1, r2] at e2
      push_cast
      linear_combination e2
    rw [Finset.sum_congr rfl each, ← Finset.mul_sum, share_sum hcs]
    push_cast
    ring

/-- Of `N` quanta the second wave gets `s ^ 2 N` in the mean. -/
theorem share_mean' {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (N : ℕ) : ∑ p ∈ Finset.antidiagonal N, (p.2 : ℝ) * share c s p.1 p.2 ^ 2 = s ^ 2 * N := by
  have each : ∀ p ∈ Finset.antidiagonal N, (p.2 : ℝ) * share c s p.1 p.2 ^ 2 = N * share c s p.1 p.2 ^ 2 - (p.1 : ℝ) * share c s p.1 p.2 ^ 2 := fun p hp => by
    have eN : (p.1 : ℝ) + p.2 = N := by exact_mod_cast Finset.mem_antidiagonal.mp hp
    rw [← eN]
    ring
  rw [Finset.sum_congr rfl each, Finset.sum_sub_distrib, ← Finset.mul_sum, share_sum hcs, share_mean hcs]
  linear_combination (-(N : ℝ)) * hcs

/-- **Sums over two numbers of quanta, taken level by level.** If the weights of all ways to share `N` quanta add up to `g N`, then a sum over both numbers of quanta is a sum over the total number. -/
theorem by_levels {w : ℕ → ℕ → ℝ} (w0 : ∀ m n, 0 ≤ w m n) {g : ℕ → ℝ} (hw : ∀ N, ∑ p ∈ Finset.antidiagonal N, w p.1 p.2 = g N) {a : ℕ → ℝ} (a0 : ∀ N, 0 ≤ a N) {T : ℝ} (h : HasSum (fun N => g N * a N) T) :
    HasSum (fun p : ℕ × ℕ => w p.1 p.2 * a (p.1 + p.2)) T := by
  have fib : ∀ N, HasSum (fun x : Finset.antidiagonal N => ((fun p : ℕ × ℕ => w p.1 p.2 * a (p.1 + p.2)) ∘ Finset.sigmaAntidiagonalEquivProd) ⟨N, x⟩) (g N * a N) := fun N => by
    have e : (fun x : Finset.antidiagonal N => ((fun p : ℕ × ℕ => w p.1 p.2 * a (p.1 + p.2)) ∘ Finset.sigmaAntidiagonalEquivProd) ⟨N, x⟩) = fun x => w x.1.1 x.1.2 * a N := by
      funext x
      show w x.1.1 x.1.2 * a (x.1.1 + x.1.2) = _
      rw [Finset.mem_antidiagonal.mp x.2]
    have k := hasSum_fintype (fun x : Finset.antidiagonal N => w x.1.1 x.1.2 * a N)
    rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.antidiagonal N) (fun p => w p.1 p.2 * a N), ← Finset.sum_mul, hw] at k
    rw [e]
    exact k
  rw [← Finset.sigmaAntidiagonalEquivProd.hasSum_iff]
  refine HasSum.sigma_of_hasSum h fib ((summable_sigma_of_nonneg fun x => ?_).2 ⟨fun N => (fib N).summable, ?_⟩)
  · exact mul_nonneg (w0 _ _) (a0 _)
  · exact h.summable.congr fun N => (fib N).tsum_eq.symm

omit [CompleteSpace W] in
theorem split_norm (c s : ℝ) (χ : ℕ → W) (m n : ℕ) : ‖split c s χ m n‖ ^ 2 = share c s m n ^ 2 * ‖χ (m + n)‖ ^ 2 := by
  rw [split, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

omit [CompleteSpace W] in
/-- The state that shares the quanta has the length one. -/
theorem split_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {χ : ℕ → W} (one : HasSum (fun n => ‖χ n‖ ^ 2) 1) : HasSum (fun p : ℕ × ℕ => ‖split c s χ p.1 p.2‖ ^ 2) 1 := by
  have k := by_levels (w := fun m n => share c s m n ^ 2) (g := fun _ => 1) (a := fun N => ‖χ N‖ ^ 2) (T := 1) (fun m n => sq_nonneg _) (share_sum hcs) (fun N => sq_nonneg _) (by simpa only [one_mul] using one)
  rw [show (fun p : ℕ × ℕ => ‖split c s χ p.1 p.2‖ ^ 2) = fun p => share c s p.1 p.2 ^ 2 * ‖χ (p.1 + p.2)‖ ^ 2 from funext fun p => split_norm c s χ p.1 p.2]
  exact k

omit [CompleteSpace W] in
/-- **The first wave gets the part `c ^ 2` of the quanta in the mean.** `T` is the mean number of quanta of the one wave and one more. -/
theorem split_first {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {χ : ℕ → W} (one : HasSum (fun n => ‖χ n‖ ^ 2) 1) {T : ℝ} (mean : HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖χ n‖ ^ 2) T) :
    HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) * ‖split c s χ p.1 p.2‖ ^ 2) (c ^ 2 * T + s ^ 2) := by
  rw [show (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) * ‖split c s χ p.1 p.2‖ ^ 2) = fun p => (((p.1 : ℝ) + 1) * share c s p.1 p.2 ^ 2) * ‖χ (p.1 + p.2)‖ ^ 2 from funext fun p => by rw [split_norm, mul_assoc]]
  refine by_levels (w := fun m n => ((m : ℝ) + 1) * share c s m n ^ 2) (g := fun N => c ^ 2 * N + 1) (a := fun N => ‖χ N‖ ^ 2) (fun m n => by positivity) (fun N => ?_) (fun N => sq_nonneg _) ?_
  · simp only [add_mul, one_mul]
    rw [Finset.sum_add_distrib, share_sum hcs, share_mean hcs]
  · convert (mean.mul_left (c ^ 2)).add (one.mul_left (s ^ 2)) using 1
    · funext N
      linear_combination (-‖χ N‖ ^ 2) * hcs
    · rw [mul_one]

omit [CompleteSpace W] in
/-- **The second wave gets the part `s ^ 2` of the quanta in the mean.** -/
theorem split_second {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {χ : ℕ → W} (one : HasSum (fun n => ‖χ n‖ ^ 2) 1) {T : ℝ} (mean : HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖χ n‖ ^ 2) T) :
    HasSum (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) * ‖split c s χ p.1 p.2‖ ^ 2) (s ^ 2 * T + c ^ 2) := by
  rw [show (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) * ‖split c s χ p.1 p.2‖ ^ 2) = fun p => (((p.2 : ℝ) + 1) * share c s p.1 p.2 ^ 2) * ‖χ (p.1 + p.2)‖ ^ 2 from funext fun p => by rw [split_norm, mul_assoc]]
  refine by_levels (w := fun m n => ((n : ℝ) + 1) * share c s m n ^ 2) (g := fun N => s ^ 2 * N + 1) (a := fun N => ‖χ N‖ ^ 2) (fun m n => by positivity) (fun N => ?_) (fun N => sq_nonneg _) ?_
  · simp only [add_mul, one_mul]
    rw [Finset.sum_add_distrib, share_sum hcs, share_mean' hcs]
  · convert (mean.mul_left (s ^ 2)).add (one.mul_left (c ^ 2)) using 1
    · funext N
      linear_combination (-‖χ N‖ ^ 2) * hcs
    · rw [mul_one]

/-- **What the two waves do to the shared state** is the share of what the one wave does. The first wave acts by `c` times and the second one by `s` times the quantity `D` of the one wave. -/
theorem split_acts {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (D : W →L[ℂ] W) (χ : ℕ → W) (m n : ℕ) :
    acts ((c : ℂ) • D) (fun m => split c s χ m n) m + acts ((s : ℂ) • D) (split c s χ m) n = ((share c s m n : ℝ) : ℂ) • acts D χ (m + n) := by
  have ac : adjoint ((c : ℂ) • D) = (c : ℂ) • adjoint D := by rw [map_smulₛₗ, Complex.conj_ofReal]
  have as : adjoint ((s : ℂ) • D) = (s : ℂ) • adjoint D := by rw [map_smulₛₗ, Complex.conj_ofReal]
  have p1 : (√(m : ℝ) : ℂ) • ((c : ℂ) • D) (split c s χ (m - 1) n) = ((√(m : ℝ) * (c * share c s (m - 1) n) : ℝ) : ℂ) • D (χ (m + n - 1)) := by
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, show m + 1 + n - 1 = m + n by omega, split, smul_apply, map_smul, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
  have p2 : (√(n : ℝ) : ℂ) • ((s : ℂ) • D) (split c s χ m (n - 1)) = ((√(n : ℝ) * (s * share c s m (n - 1)) : ℝ) : ℂ) • D (χ (m + n - 1)) := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, show m + (n + 1) - 1 = m + n by omega, split, smul_apply, map_smul, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
  have p3 : (√((m : ℝ) + 1) : ℂ) • adjoint ((c : ℂ) • D) (split c s χ (m + 1) n) = ((√((m : ℝ) + 1) * (c * share c s (m + 1) n) : ℝ) : ℂ) • adjoint D (χ (m + n + 1)) := by
    rw [ac, split, show m + 1 + n = m + n + 1 by omega, smul_apply, map_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have p4 : (√((n : ℝ) + 1) : ℂ) • adjoint ((s : ℂ) • D) (split c s χ m (n + 1)) = ((√((n : ℝ) + 1) * (s * share c s m (n + 1)) : ℝ) : ℂ) • adjoint D (χ (m + n + 1)) := by
    rw [as, split, show m + (n + 1) = m + n + 1 by omega, smul_apply, map_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hd : ((√(m : ℝ) * (c * share c s (m - 1) n) : ℝ) : ℂ) + ((√(n : ℝ) * (s * share c s m (n - 1)) : ℝ) : ℂ) = ((share c s m n : ℝ) : ℂ) * (√((m + n : ℕ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul, share_down, Nat.cast_add, mul_comm]
  have hu : ((√((m : ℝ) + 1) * (c * share c s (m + 1) n) : ℝ) : ℂ) + ((√((n : ℝ) + 1) * (s * share c s m (n + 1)) : ℝ) : ℂ) = ((share c s m n : ℝ) : ℂ) * (√(((m + n : ℕ) : ℝ) + 1) : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_mul, share_up hcs, Nat.cast_add, mul_comm]
  simp only [acts]
  rw [p1, p2, p3, p4]
  calc _ = (((√(m : ℝ) * (c * share c s (m - 1) n) : ℝ) : ℂ) + ((√(n : ℝ) * (s * share c s m (n - 1)) : ℝ) : ℂ)) • D (χ (m + n - 1)) + (((√((m : ℝ) + 1) * (c * share c s (m + 1) n) : ℝ) : ℂ) + ((√((n : ℝ) + 1) * (s * share c s m (n + 1)) : ℝ) : ℂ)) • adjoint D (χ (m + n + 1)) := by module
    _ = _ := by rw [hd, hu]; module

/-- **One wave seen as two.** Take any state `χ` of one wave and the rest with one exact energy `E`, where the wave acts on the rest by `D`. Share its quanta between two waves of the same frequency with the amplitudes `c` and `s`, `c ^ 2 + s ^ 2 = 1`. This is a state of two waves and the rest with the same exact energy, and the two waves act on the rest by `c D` and `s D`. -/
theorem split_both {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {f E : ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {D : W →L[ℂ] W} {χ : ℕ → W} (st : Rests f R D E χ) : Both f f R ((c : ℂ) • D) ((s : ℂ) • D) E (split c s χ) where
  one := split_one hcs st.one
  rule m n t := by
    have h := (st.rule (m + n) t).const_smul ((share c s m n : ℝ) : ℂ)
    have ef : (fun t => turn ((f * m + f * n - E) * t) • (R t).symm (split c s χ m n)) = fun t => ((share c s m n : ℝ) : ℂ) • (turn ((f * (m + n : ℕ) - E) * t) • (R t).symm (χ (m + n))) := by
      funext t
      rw [split, map_smul, smul_comm, Nat.cast_add, mul_add]
    rw [ef, split_acts hcs]
    refine h.congr_deriv ?_
    rw [map_smul, Nat.cast_add, mul_add, smul_comm ((share c s m n : ℝ) : ℂ) (-Complex.I), smul_comm ((share c s m n : ℝ) : ℂ) (turn _)]

/-- **There are such states**, with weak quanta and waves of a bounded strength. The matter has finitely many independent states, any energy `h` and any coupling `d`. Then for every small enough strength `l` of single quanta there is a state `χ` of one wave and the matter with one exact energy, and the state that shares its quanta between two waves fulfils all that `Clocksagree.two_clocks` and `Tiedclocks.one_question` ask for: the two waves act by `l c d` and `l s d`, the means are finite, and the strengths of both waves have a bound `G` that does not depend on `l`. -/
theorem there_are [FiniteDimensional ℂ W] [Nontrivial W] {f : ℝ} (f0 : 0 < f) {h : W →L[ℂ] W} (self : adjoint h = h) (d : W →L[ℂ] W) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ R : ℝ → W ≃ₗᵢ[ℂ] W, Goes R ∧ (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) ∧ ∃ l₀ G : ℝ, 0 < l₀ ∧ 0 < G ∧ ∀ l, 0 < l → l ≤ l₀ →
      ∃ (E TA TB : ℝ) (χ : ℕ → W), Rests f R ((l : ℂ) • d) E χ ∧ Both f f R ((l : ℂ) • ((c : ℂ) • d)) ((l : ℂ) • ((s : ℂ) • d)) E (split c s χ) ∧
        HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) * ‖split c s χ p.1 p.2‖ ^ 2) TA ∧ HasSum (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) * ‖split c s χ p.1 p.2‖ ^ 2) TB ∧ l ^ 2 * TA ≤ G ^ 2 ∧ l ^ 2 * TB ≤ G ^ 2 := by
  obtain ⟨R, cont, group, hR⟩ := Atomintime.has_law self
  have zero : ∀ w, R 0 w = w := fun w => (R 0).injective (by rw [← group, add_zero])
  obtain ⟨a, b, l₀, a0, b0, l00, states⟩ := Onewave.there_are f0 self d
  set B := b + l₀ ^ 2 with hB
  have B0 : 0 < B := by positivity
  set K := 9 * ((‖h‖ + f + ‖d‖ * √B) / f) ^ 2 with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨R, ⟨zero, group, cont⟩, hR, l₀, √(B * K + 1), l00, Real.sqrt_pos.mpr (by positivity), fun l l0 le => ?_⟩
  obtain ⟨E, χ, st, low, high⟩ := states l l0 le
  have N0 : 0 < E / f := pos_of_mul_pos_right (a0.trans_le low) (sq_nonneg l)
  have E0 : 0 ≤ E := by have := mul_pos N0 f0; rw [div_mul_cancel₀ _ f0.ne'] at this; exact this.le
  have lB : l ^ 2 * (E / f + 1) ≤ B := by
    have := pow_le_pow_left₀ l0.le le 2
    rw [mul_add, mul_one]
    linarith
  have hG : ‖(l : ℂ) • d‖ * √(E / f + 1) ≤ ‖d‖ * √B := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg l0.le]
    have : l * √(E / f + 1) ≤ √B := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact lB)
    have := mul_le_mul_of_nonneg_left this (norm_nonneg d)
    linarith
  obtain ⟨ms, mb⟩ := Openstates.near_mean st f0 E0 le_rfl hG
  have r : Rests f R ((l : ℂ) • d) E χ := Openstates.by_law st hR
  set T := ∑' n : ℕ, ((n : ℝ) + 1) * ‖χ n‖ ^ 2 with hT
  have T1 : 1 ≤ T := hasSum_le (fun n => by nlinarith [sq_nonneg ‖χ n‖, Nat.cast_nonneg (α := ℝ) n]) st.one ms.hasSum
  have lT : l ^ 2 * T ≤ B * K := calc l ^ 2 * T ≤ l ^ 2 * ((E / f + 1) * K) := mul_le_mul_of_nonneg_left mb (sq_nonneg _)
    _ = l ^ 2 * (E / f + 1) * K := by ring
    _ ≤ B * K := mul_le_mul_of_nonneg_right lB K0
  have both := split_both hcs r
  rw [smul_comm (c : ℂ) (l : ℂ) d, smul_comm (s : ℂ) (l : ℂ) d] at both
  have ca : c ^ 2 * T + s ^ 2 ≤ T := by nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr T1)]
  have cb : s ^ 2 * T + c ^ 2 ≤ T := by nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr T1)]
  refine ⟨E, c ^ 2 * T + s ^ 2, s ^ 2 * T + c ^ 2, χ, r, both, split_first hcs st.one ms.hasSum, split_second hcs st.one ms.hasSum, ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    have := mul_le_mul_of_nonneg_left ca (sq_nonneg l)
    linarith
  · rw [Real.sq_sqrt (by positivity)]
    have := mul_le_mul_of_nonneg_left cb (sq_nonneg l)
    linarith

/-- **Two clocks and the world, for states that exist.** The matter has finitely many independent states, any energy `h` and any coupling `d`. Two waves of the same frequency act on it by `l c d` and `l s d`. Then for every small enough strength `l` of single quanta there is a state of all three with one exact energy for which all that `Clocksagree.two_clocks` says is true: for each pair of blocks and each place of both hands there is one story of the matter, after any time `t` the squares of all errors add up to at most `(t ε) ^ 2`, and the chances of the places of the hands have changed by at most `2 t ε`. Here `ε` goes to zero with `l`, because the bound `G` for the strengths of the waves does not depend on `l`. -/
theorem tied_clocks [FiniteDimensional ℂ W] [Nontrivial W] {f : ℝ} (f0 : 0 < f) {h : W →L[ℂ] W} (self : adjoint h = h) (d : W →L[ℂ] W) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ R : ℝ → W ≃ₗᵢ[ℂ] W, Goes R ∧ ∃ l₀ G : ℝ, 0 < l₀ ∧ 0 < G ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (φ : ℕ → ℕ → W), Both f f R ((l : ℂ) • ((c : ℂ) • d)) ((l : ℂ) • ((s : ℂ) • d)) E φ ∧
      ∃ L M s₁ s₂ : ℕ, G / l ≤ L ∧ G / l ≤ M ∧ 0 < s₁ ∧ s₁ ≤ L ∧ 0 < s₂ ∧ s₂ ≤ M ∧ ∃ ψ : ℕ → ℕ → ℕ → ℕ → ℝ → W,
        (∀ i j p q, Story f f R ((l : ℂ) • ((c : ℂ) • d)) ((l : ℂ) • ((s : ℂ) • d)) E φ (start s₁ L i) (size s₁ L i) (start s₂ M j) (size s₂ M j) (angle (size s₁ L i) p) (angle (size s₂ M j) q) (ψ i j p q)) ∧
        ∀ (I J : ℕ) (t : ℝ), 0 ≤ t →
          ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s₁ L i), ∑ q ∈ Finset.range (size s₂ M j),
            ‖turn (-E * t) • shown (start s₁ L i) (size s₁ L i) (start s₂ M j) (size s₂ M j) φ (angle (size s₁ L i) p + f * t) (angle (size s₂ M j) q + f * t) - ψ i j p q t‖ ^ 2 ≤ (t * (8 * √(‖(c : ℂ) • d‖ ^ 2 * ((G + l) * l) + ‖(s : ℂ) • d‖ ^ 2 * ((G + l) * l)))) ^ 2 ∧
          ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range J, ∑ p ∈ Finset.range (size s₁ L i), ∑ q ∈ Finset.range (size s₂ M j),
            |‖shown (start s₁ L i) (size s₁ L i) (start s₂ M j) (size s₂ M j) φ (angle (size s₁ L i) p + f * t) (angle (size s₂ M j) q + f * t)‖ ^ 2 - ‖shown (start s₁ L i) (size s₁ L i) (start s₂ M j) (size s₂ M j) φ (angle (size s₁ L i) p) (angle (size s₂ M j) q)‖ ^ 2| ≤ 2 * (t * (8 * √(‖(c : ℂ) • d‖ ^ 2 * ((G + l) * l) + ‖(s : ℂ) • d‖ ^ 2 * ((G + l) * l)))) := by
  obtain ⟨R, law, -, l₀, G, l00, G0, all⟩ := there_are f0 self d hcs
  refine ⟨R, law, l₀, G, l00, G0, fun l l0 le => ?_⟩
  obtain ⟨E, TA, TB, χ, -, both, meanA, meanB, strongA, strongB⟩ := all l l0 le
  exact ⟨E, split c s χ, both, two_clocks l0 l0 G0 G0 law both meanA meanB strongA strongB⟩

#print axioms root_first
#print axioms root_second
#print axioms share_first
#print axioms share_second
#print axioms share_up
#print axioms down_first
#print axioms down_second
#print axioms share_down
#print axioms share_sum
#print axioms share_mean
#print axioms share_mean'
#print axioms by_levels
#print axioms split_norm
#print axioms split_one
#print axioms split_first
#print axioms split_second
#print axioms split_acts
#print axioms split_both
#print axioms there_are
#print axioms tied_clocks
end Tiedsplit
