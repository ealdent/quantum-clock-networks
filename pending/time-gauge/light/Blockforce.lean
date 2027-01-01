import Blocks

/- **How much true light differs from a classical wave on a block, and where to cut.** On the block of `L` numbers that begins with `c`, the interaction is compared with the force of a classical wave with the strength of `c` quanta. The difference `rest` is written down exactly (`rest_eq`). Over a full round its mean square is small (`rest_round`): inside the block the roots of the numbers differ by at most `√L`, and at the two ends only the states next to the cut count, which is `loss`. The blocks can be cut at `L` different places. For one of them all losses together are at most the `L`-th part of the whole (`good_cut`). So for every state with a finite mean number of quanta all rests together are small (`all_rests`). -/
namespace Blockforce
open ContinuousLinearMap MeasureTheory Blocks
open Wavecourse (force)
open OneTime (turn turn_norm turn_add)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **What the interaction does to the state**, with the true strength of light. The operator `A` belongs to the quantum that is given to the wave, and its adjoint to the quantum that is taken. -/
noncomputable def acts (A : W →L[ℂ] W) (φ : ℕ → W) (n : ℕ) : W := (√(n : ℝ) : ℂ) • A (φ (n - 1)) + (√((n : ℝ) + 1) : ℂ) • adjoint A (φ (n + 1))

/-- What the interaction does beyond the force of the classical wave with `c` quanta, seen on the block at the angle `θ`. -/
noncomputable def rest (c L : ℕ) (A : W →L[ℂ] W) (φ : ℕ → W) (θ : ℝ) : W := view c L (acts A φ) θ - force c A θ (view c L φ θ)

/-- The part of the rest with one quantum more. -/
noncomputable def up (c L : ℕ) (A : W →L[ℂ] W) (φ : ℕ → W) (n : ℕ) : W := (((if n < c + L then √(n : ℝ) else 0) - (if c < n then √(c : ℝ) else 0) : ℝ) : ℂ) • A (φ (n - 1))

/-- The part of the rest with one quantum less. -/
noncomputable def down (c L : ℕ) (A : W →L[ℂ] W) (φ : ℕ → W) (n : ℕ) : W := (((if c < n then √(n : ℝ) else 0) - (if n < c + L then √(c : ℝ) else 0) : ℝ) : ℂ) • adjoint A (φ n)

/-- **The rest, exactly.** -/
theorem rest_eq (c L : ℕ) (A : W →L[ℂ] W) (φ : ℕ → W) (θ : ℝ) : rest c L A φ θ = ∑ n ∈ Finset.Ico c (c + L + 1), turn (n * θ) • up c L A φ n + turn (-θ) • ∑ n ∈ Finset.Ico c (c + L + 1), turn (n * θ) • down c L A φ n := by
  have top : ∀ g : ℕ → W, ∑ n ∈ Finset.Ico c (c + L + 1), (if n < c + L then g n else 0) = ∑ n ∈ block c L, g n := fun g => by
    rw [Finset.sum_Ico_succ_top (by omega), if_neg (lt_irrefl _), add_zero]
    exact Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_Ico.mp hn).2
  have bot : ∀ g : ℕ → W, ∑ n ∈ Finset.Ico c (c + L + 1), (if c < n then g n else 0) = ∑ n ∈ block c L, g (n + 1) := fun g => by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), if_neg (lt_irrefl _), zero_add, ← Finset.sum_Ico_add' (fun n => if c < n then g n else 0) c (c + L) 1]
    exact Finset.sum_congr rfl fun n hn => if_pos (Nat.lt_succ_of_le (Finset.mem_Ico.mp hn).1)
  have u : ∀ n : ℕ, turn (n * θ) • up c L A φ n = (if n < c + L then turn (n * θ) • (√(n : ℝ) : ℂ) • A (φ (n - 1)) else 0) - (if c < n then turn (n * θ) • (√(c : ℝ) : ℂ) • A (φ (n - 1)) else 0) := fun n => by
    rw [up]
    split_ifs <;> push_cast <;> module
  have v : ∀ n : ℕ, turn (n * θ) • down c L A φ n = (if c < n then turn (n * θ) • (√(n : ℝ) : ℂ) • adjoint A (φ n) else 0) - (if n < c + L then turn (n * θ) • (√(c : ℝ) : ℂ) • adjoint A (φ n) else 0) := fun n => by
    rw [down]
    split_ifs <;> push_cast <;> module
  simp only [u, v, Finset.sum_sub_distrib, top, bot]
  have f0 : force c A θ (view c L φ θ) = (√(c : ℝ) : ℂ) • (turn θ • A (view c L φ θ) + turn (-θ) • adjoint A (view c L φ θ)) := rfl
  rw [rest, f0, view, view, map_sum, map_sum]
  simp only [acts, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_sub, map_smul, add_tsub_cancel_right]
  have t1 : ∀ n : ℕ, turn (((n + 1 : ℕ) : ℝ) * θ) = turn θ * turn (n * θ) := fun n => by
    rw [← turn_add]
    congr 1
    push_cast
    ring
  have t2 : ∀ n : ℕ, turn (-θ) * turn (((n + 1 : ℕ) : ℝ) * θ) = turn (n * θ) := fun n => by
    rw [← turn_add]
    congr 1
    push_cast
    ring
  have e1 : ∀ n : ℕ, turn (((n + 1 : ℕ) : ℝ) * θ) • (√(c : ℝ) : ℂ) • A (φ n) = (√(c : ℝ) : ℂ) • turn θ • turn (n * θ) • A (φ n) := fun n => by
    rw [t1]
    module
  have e2 : ∀ n : ℕ, turn (-θ) • turn (((n + 1 : ℕ) : ℝ) * θ) • (√((n + 1 : ℕ) : ℝ) : ℂ) • adjoint A (φ (n + 1)) = turn (n * θ) • (√((n : ℝ) + 1) : ℂ) • adjoint A (φ (n + 1)) := fun n => by
    rw [smul_smul (turn (-θ)), t2]
    push_cast
    rfl
  have e3 : ∀ n : ℕ, turn (-θ) • turn ((n : ℝ) * θ) • (√(c : ℝ) : ℂ) • adjoint A (φ n) = (√(c : ℝ) : ℂ) • turn (-θ) • turn (n * θ) • adjoint A (φ n) := fun n => by module
  simp only [e1, e2, e3]
  abel

/-- What is lost if a cut is made before the number `e`. -/
noncomputable def loss (φ : ℕ → W) (e : ℕ) : ℝ := e * (‖φ (e - 1)‖ ^ 2 + ‖φ e‖ ^ 2)

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem loss_nonneg (φ : ℕ → W) (e : ℕ) : 0 ≤ loss φ e := by unfold loss; positivity

theorem root_gap {c n L : ℕ} (le : c ≤ n) (near : n ≤ c + L) : (√(n : ℝ) - √(c : ℝ)) ^ 2 ≤ L := by
  have cn : (c : ℝ) ≤ n := by exact_mod_cast le
  have nl : (n : ℝ) ≤ c + L := by exact_mod_cast near
  have r := Real.sqrt_le_sqrt cn
  have a := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)
  have b := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ c)
  have := Real.sqrt_nonneg (c : ℝ)
  nlinarith

/-- **The parts of the rest are small.** Inside the block the difference of the roots counts, and at the two ends the loss. -/
theorem parts_small {c L : ℕ} (L0 : 0 < L) (A : W →L[ℂ] W) (φ : ℕ → W) :
    ∑ n ∈ Finset.Ico c (c + L + 1), ‖up c L A φ n‖ ^ 2 + ∑ n ∈ Finset.Ico c (c + L + 1), ‖down c L A φ n‖ ^ 2 ≤ ‖A‖ ^ 2 * (2 * L * ∑ n ∈ block c L, ‖φ n‖ ^ 2 + loss φ c + loss φ (c + L)) := by
  have sq : ∀ (x : ℝ) (B : W →L[ℂ] W) (v : W), ‖B‖ ≤ ‖A‖ → ‖(x : ℂ) • B v‖ ^ 2 ≤ ‖A‖ ^ 2 * (x ^ 2 * ‖v‖ ^ 2) := fun x B v hB => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have k := pow_le_pow_left₀ (norm_nonneg _) ((B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) 2
    rw [mul_pow] at k
    nlinarith [sq_nonneg x]
  have adj : ‖adjoint A‖ ≤ ‖A‖ := (LinearIsometryEquiv.norm_map _ _).le
  have hu : ∀ n, ‖up c L A φ n‖ ^ 2 ≤ ‖A‖ ^ 2 * (((if n < c + L then √(n : ℝ) else 0) - (if c < n then √(c : ℝ) else 0)) ^ 2 * ‖φ (n - 1)‖ ^ 2) := fun n => sq _ _ _ le_rfl
  have hd : ∀ n, ‖down c L A φ n‖ ^ 2 ≤ ‖A‖ ^ 2 * (((if c < n then √(n : ℝ) else 0) - (if n < c + L then √(c : ℝ) else 0)) ^ 2 * ‖φ n‖ ^ 2) := fun n => sq _ _ _ adj
  refine (add_le_add (Finset.sum_le_sum fun n _ => hu n) (Finset.sum_le_sum fun n _ => hd n)).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have c0 : (0 : ℝ) ≤ c := by positivity
  have cL : (0 : ℝ) ≤ ((c + L : ℕ) : ℝ) := by positivity
  have inner : ∀ n ∈ Finset.Ico (c + 1) (c + L), (√(n : ℝ) - √(c : ℝ)) ^ 2 ≤ L := fun n hn => by
    have := Finset.mem_Ico.mp hn
    exact root_gap (by omega) (by omega)
  have U : ∑ n ∈ Finset.Ico c (c + L + 1), ((if n < c + L then √(n : ℝ) else 0) - (if c < n then √(c : ℝ) else 0)) ^ 2 * ‖φ (n - 1)‖ ^ 2 ≤ L * ∑ n ∈ block c L, ‖φ n‖ ^ 2 + c * ‖φ (c - 1)‖ ^ 2 + c * ‖φ (c + L - 1)‖ ^ 2 := by
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega), if_pos (by omega : c < c + L), if_neg (lt_irrefl c), if_neg (lt_irrefl (c + L)), sub_zero, zero_sub, neg_sq, Real.sq_sqrt c0]
    have mid : ∑ n ∈ Finset.Ico (c + 1) (c + L), ((if n < c + L then √(n : ℝ) else 0) - (if c < n then √(c : ℝ) else 0)) ^ 2 * ‖φ (n - 1)‖ ^ 2 ≤ L * ∑ n ∈ block c L, ‖φ n‖ ^ 2 := by
      have a : ∑ n ∈ Finset.Ico (c + 1) (c + L), ‖φ (n - 1)‖ ^ 2 ≤ ∑ n ∈ block c L, ‖φ n‖ ^ 2 := by
        obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
        rw [show c + (L' + 1) = c + L' + 1 by omega, ← Finset.sum_Ico_add' (fun n => ‖φ (n - 1)‖ ^ 2) c (c + L') 1]
        simp only [add_tsub_cancel_right]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega)) fun _ _ _ => sq_nonneg _
      refine (Finset.sum_le_sum fun n hn => ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg L)))
      have := Finset.mem_Ico.mp hn
      rw [if_pos this.2, if_pos (by omega)]
      exact mul_le_mul_of_nonneg_right (inner n hn) (sq_nonneg _)
    linarith
  have D : ∑ n ∈ Finset.Ico c (c + L + 1), ((if c < n then √(n : ℝ) else 0) - (if n < c + L then √(c : ℝ) else 0)) ^ 2 * ‖φ n‖ ^ 2 ≤ L * ∑ n ∈ block c L, ‖φ n‖ ^ 2 + c * ‖φ c‖ ^ 2 + (c + L : ℕ) * ‖φ (c + L)‖ ^ 2 := by
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega), if_pos (by omega : c < c + L), if_neg (lt_irrefl c), if_neg (lt_irrefl (c + L)), if_pos (by omega : c < c + L), sub_zero, zero_sub, neg_sq, Real.sq_sqrt c0, Real.sq_sqrt cL]
    have mid : ∑ n ∈ Finset.Ico (c + 1) (c + L), ((if c < n then √(n : ℝ) else 0) - (if n < c + L then √(c : ℝ) else 0)) ^ 2 * ‖φ n‖ ^ 2 ≤ L * ∑ n ∈ block c L, ‖φ n‖ ^ 2 := by
      have a : ∑ n ∈ Finset.Ico (c + 1) (c + L), ‖φ n‖ ^ 2 ≤ ∑ n ∈ block c L, ‖φ n‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega)) fun _ _ _ => sq_nonneg _
      refine (Finset.sum_le_sum fun n hn => ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg L)))
      have := Finset.mem_Ico.mp hn
      rw [if_pos this.2, if_pos (by omega)]
      exact mul_le_mul_of_nonneg_right (inner n hn) (sq_nonneg _)
    linarith
  have more : (c : ℝ) * ‖φ (c + L - 1)‖ ^ 2 ≤ (c + L : ℕ) * ‖φ (c + L - 1)‖ ^ 2 := mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) (sq_nonneg _)
  unfold loss
  linarith

omit [CompleteSpace W] in
theorem view_cont (c L : ℕ) (φ : ℕ → W) (f : ℝ) : Continuous fun s : ℝ => view c L φ (f * s) := wave_cont _ _ _

theorem force_cont (c : ℕ) (A : W →L[ℂ] W) (f : ℝ) : Continuous fun s : ℝ => force c A (f * s) := by
  unfold force turn
  fun_prop

theorem rest_cont (c L : ℕ) (A : W →L[ℂ] W) (φ : ℕ → W) (f : ℝ) : Continuous fun s : ℝ => rest c L A φ (f * s) :=
  (view_cont c L (acts A φ) f).sub ((force_cont c A f).clm_apply (view_cont c L φ f))

/-- **The mean square of the rest over a full round.** -/
theorem rest_round {f : ℝ} (f0 : 0 < f) {c L : ℕ} (L0 : 0 < L) (A : W →L[ℂ] W) (φ : ℕ → W) :
    ∫ s in (0 : ℝ)..2 * Real.pi / f, ‖rest c L A φ (f * s)‖ ^ 2 ≤ 2 * (2 * Real.pi / f) * (‖A‖ ^ 2 * (2 * L * ∑ n ∈ block c L, ‖φ n‖ ^ 2 + loss φ c + loss φ (c + L))) := by
  have P0 : 0 ≤ 2 * Real.pi / f := by positivity
  set X : ℝ → W := fun s => ∑ n ∈ Finset.Ico c (c + L + 1), turn (n * (f * s)) • up c L A φ n with hX
  set Y : ℝ → W := fun s => ∑ n ∈ Finset.Ico c (c + L + 1), turn (n * (f * s)) • down c L A φ n with hY
  have cX : Continuous X := wave_cont _ _ _
  have cY : Continuous Y := wave_cont _ _ _
  have k : ∀ s, ‖rest c L A φ (f * s)‖ ^ 2 ≤ 2 * ‖X s‖ ^ 2 + 2 * ‖Y s‖ ^ 2 := fun s => by
    have a : ‖rest c L A φ (f * s)‖ ≤ ‖X s‖ + ‖Y s‖ := by
      rw [rest_eq]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, turn_norm, one_mul]
    have b := pow_le_pow_left₀ (norm_nonneg _) a 2
    nlinarith [sq_nonneg (‖X s‖ - ‖Y s‖)]
  refine (intervalIntegral.integral_mono_on P0 (((rest_cont c L A φ f).norm.pow 2).intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => k s).trans ?_
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, full_round f0, full_round f0]
  have p := mul_le_mul_of_nonneg_left (parts_small L0 A φ (c := c)) (by positivity : 0 ≤ 2 * (2 * Real.pi / f))
  linarith

/-- Where the block `i` begins: the first cut is made before the number `s`, and then one follows after every `L` numbers. -/
def start (s L : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => s + L * i

/-- How many numbers the block `i` has. -/
def size (s L : ℕ) : ℕ → ℕ
  | 0 => s
  | _ + 1 => L

/-- The blocks follow each other without a gap. -/
theorem next (s L i : ℕ) : start s L (i + 1) = start s L i + size s L i := by
  cases i with
  | zero => simp [start, size]
  | succ i => simp only [start, size]; ring

theorem start_mono (s L : ℕ) : Monotone (start s L) := monotone_nat_of_le_succ fun i => by rw [next]; exact Nat.le_add_right _ _

/-- **Different blocks have no number in common.** -/
theorem apart (s L : ℕ) {i j : ℕ} (ne : i ≠ j) : Disjoint (block (start s L i) (size s L i)) (block (start s L j) (size s L j)) := by
  have k : ∀ {i j : ℕ}, i < j → Disjoint (block (start s L i) (size s L i)) (block (start s L j) (size s L j)) := fun {i j} ij => by
    rw [Finset.disjoint_left]
    intro n hn hm
    have a := Finset.mem_Ico.mp hn
    have b := Finset.mem_Ico.mp hm
    have c := start_mono s L (Nat.succ_le_of_lt ij)
    rw [Nat.succ_eq_add_one, next] at c
    omega
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact k h
  · exact (k h).symm

/-- The first `I` blocks together are all numbers below the next beginning. -/
theorem blocks_sum (s L : ℕ) (g : ℕ → ℝ) (I : ℕ) : ∑ i ∈ Finset.range I, ∑ n ∈ block (start s L i) (size s L i), g n = ∑ n ∈ Finset.range (start s L I), g n := by
  induction I with
  | zero => simp [start]
  | succ I ih => rw [Finset.sum_range_succ, ih, next, block, Finset.sum_range_add_sum_Ico _ (Nat.le_add_right _ _)]

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- **A good place to cut.** The mean of the number of quanta and one more is `T`. Then there is a first cut before one of the numbers `1, …, L` such that the losses at all cuts together are at most `2 T / L`. -/
theorem good_cut {φ : ℕ → W} {T : ℝ} (mean : HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖φ n‖ ^ 2) T) {L : ℕ} (L0 : 0 < L) : ∃ s, 0 < s ∧ s ≤ L ∧ ∀ I, ∑ i ∈ Finset.range I, loss φ (start s L (i + 1)) ≤ 2 * T / L := by
  have l0 : (0 : ℝ) < L := by exact_mod_cast L0
  set g : ℕ → ℝ := fun j => loss φ (j + 1) with hg
  have g0 : ∀ j, 0 ≤ g j := fun j => loss_nonneg _ _
  have le : ∀ j, g j ≤ ((j : ℝ) + 1) * ‖φ j‖ ^ 2 + (((j + 1 : ℕ) : ℝ) + 1) * ‖φ (j + 1)‖ ^ 2 := fun j => by
    rw [hg]
    simp only [loss, add_tsub_cancel_right]
    push_cast
    nlinarith [sq_nonneg ‖φ (j + 1)‖]
  have sh : Summable fun j : ℕ => (((j + 1 : ℕ) : ℝ) + 1) * ‖φ (j + 1)‖ ^ 2 := (summable_nat_add_iff 1).mpr mean.summable
  have gs : Summable g := (mean.summable.add sh).of_nonneg_of_le g0 le
  have gT : ∑' j, g j ≤ 2 * T := by
    refine (gs.tsum_le_tsum le (mean.summable.add sh)).trans ?_
    rw [mean.summable.tsum_add sh, mean.tsum_eq, two_mul]
    refine add_le_add le_rfl ?_
    have k := mean.summable.sum_add_tsum_nat_add 1
    rw [mean.tsum_eq] at k
    have : 0 ≤ ∑ i ∈ Finset.range 1, ((i : ℝ) + 1) * ‖φ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  set G : ℕ → ℕ → ℝ := fun r j => if j % L = r then g j else 0 with hG
  have Gs : ∀ r, Summable (G r) := fun r => gs.of_nonneg_of_le (fun j => by rw [hG]; dsimp only; split_ifs; exacts [g0 j, le_rfl]) fun j => by rw [hG]; dsimp only; split_ifs; exacts [le_rfl, g0 j]
  have all : ∑ r ∈ Finset.range L, ∑' j, G r j = ∑' j, g j := by
    rw [← Summable.tsum_finsetSum fun r _ => Gs r]
    refine tsum_congr fun j => ?_
    rw [hG]
    dsimp only
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.mod_lt _ L0))]
  obtain ⟨r, hr, small⟩ := Finset.exists_le_of_sum_le (s := Finset.range L) (f := fun r => ∑' j, G r j) (g := fun _ => 2 * T / L) ⟨0, Finset.mem_range.mpr L0⟩ (by
    rw [all, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ l0.ne']
    exact gT)
  have rL := Finset.mem_range.mp hr
  refine ⟨r + 1, Nat.succ_pos r, rL, fun I => le_trans ?_ small⟩
  have inj : Function.Injective fun i => r + L * i := fun i j h => by
    have : L * i = L * j := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left L0 this
  have e : ∑ i ∈ Finset.range I, loss φ (start (r + 1) L (i + 1)) = ∑ j ∈ (Finset.range I).image fun i => r + L * i, G r j := by
    rw [Finset.sum_image fun _ _ _ _ h => inj h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hG]
    dsimp only
    rw [if_pos (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rL]), hg, start]
    congr 1
    ring
  rw [e]
  exact (Gs r).sum_le_tsum _ fun j _ => by rw [hG]; dsimp only; split_ifs; exacts [g0 j, le_rfl]

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- What counts on all blocks together: the lengths of the blocks and the losses at all cuts. -/
theorem blocks_small {φ : ℕ → W} (one : HasSum (fun n => ‖φ n‖ ^ 2) 1) {s L : ℕ} (sL : s ≤ L) {X : ℝ} (cut : ∀ I, ∑ i ∈ Finset.range I, loss φ (start s L (i + 1)) ≤ X) (I : ℕ) :
    ∑ i ∈ Finset.range I, (2 * size s L i * ∑ n ∈ block (start s L i) (size s L i), ‖φ n‖ ^ 2 + loss φ (start s L i) + loss φ (start s L i + size s L i)) ≤ 2 * (L + X) := by
  have szL : ∀ i, (size s L i : ℝ) ≤ L := fun i => by
    cases i
    · exact_mod_cast sL
    · exact le_rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have a : ∑ i ∈ Finset.range I, 2 * (size s L i : ℝ) * ∑ n ∈ block (start s L i) (size s L i), ‖φ n‖ ^ 2 ≤ 2 * L := by
    have b : ∑ i ∈ Finset.range I, 2 * (size s L i : ℝ) * ∑ n ∈ block (start s L i) (size s L i), ‖φ n‖ ^ 2 ≤ ∑ i ∈ Finset.range I, 2 * (L : ℝ) * ∑ n ∈ block (start s L i) (size s L i), ‖φ n‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [szL i]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine b.trans ?_
    rw [← Finset.mul_sum, blocks_sum]
    have := sum_le_hasSum (Finset.range (start s L I)) (fun _ _ => sq_nonneg _) one
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have c : ∑ i ∈ Finset.range I, loss φ (start s L i + size s L i) ≤ X := by simpa only [← next] using cut I
  have d : ∑ i ∈ Finset.range I, loss φ (start s L i) ≤ X := by
    cases I with
    | zero => simpa using cut 0
    | succ I =>
      rw [Finset.sum_range_succ', show loss φ (start s L 0) = 0 by simp [loss, start], add_zero]
      exact cut I
  linarith

/-- **All rests together are small.** -/
theorem all_rests {f : ℝ} (f0 : 0 < f) (A : W →L[ℂ] W) {φ : ℕ → W} (one : HasSum (fun n => ‖φ n‖ ^ 2) 1) {s L : ℕ} (s0 : 0 < s) (sL : s ≤ L) {X : ℝ} (cut : ∀ I, ∑ i ∈ Finset.range I, loss φ (start s L (i + 1)) ≤ X) (I : ℕ) :
    ∑ i ∈ Finset.range I, ∫ t in (0 : ℝ)..2 * Real.pi / f, ‖rest (start s L i) (size s L i) A φ (f * t)‖ ^ 2 ≤ 4 * (2 * Real.pi / f) * ‖A‖ ^ 2 * (L + X) := by
  have sz : ∀ i, 0 < size s L i := fun i => by cases i <;> simp only [size] <;> omega
  refine (Finset.sum_le_sum fun i _ => rest_round f0 (sz i) A φ).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (blocks_small one sL cut I) (by positivity : 0 ≤ 2 * (2 * Real.pi / f) * ‖A‖ ^ 2)
  linarith

#print axioms rest_eq
#print axioms loss_nonneg
#print axioms root_gap
#print axioms parts_small
#print axioms view_cont
#print axioms force_cont
#print axioms rest_cont
#print axioms rest_round
#print axioms next
#print axioms start_mono
#print axioms apart
#print axioms blocks_sum
#print axioms good_cut
#print axioms blocks_small
#print axioms all_rests
end Blockforce
