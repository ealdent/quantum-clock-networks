import Lasting
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- **A fixed shortest wavelength.** Up to the size s at most ν s² waves have come in. The energy of a wave,
   relative to the background, falls at least like the volume to the power -2/3, and it is at most e/S² when
   it comes in at the size S. This is what gravitational waves do that are longer than the horizon, if their energy has a
   limit. All sums that the theorem needs are found here. -/
namespace Wavelength
open Filter Topology Complex Bracket Comoving Excited Guests Abides Closes Lasting ContinuousLinearMap

theorem power_rate (p : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (fun s : ℝ => s ^ p) (p * s ^ (p - 1)) s := by
  have d := ((Real.hasDerivAt_log hs.ne').mul_const p).exp
  refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hs] with t ht
    exact Real.rpow_def_of_pos ht p
  · rw [← Real.rpow_def_of_pos hs, Real.rpow_sub hs, Real.rpow_one]; ring

theorem power_dies {p : ℝ} (hp : p < 0) : Tendsto (fun s : ℝ => s ^ p) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_atBot.comp (Real.tendsto_log_atTop.atTop_mul_const_of_neg hp)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (Real.rpow_def_of_pos ht p).symm

/-- A sum of powers. -/
theorem sum_le {q : ℝ} (q0 : 0 < q) (q1 : q ≤ 1) (n : ℕ) : ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (q - 1) ≤ (n : ℝ) ^ q / q := by
  induction n with
  | zero => simp [Real.zero_rpow q0.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have p : (0 : ℝ) < n + 1 := by positivity
    have h1 : (1 + -(1 / ((n : ℝ) + 1))) ^ q ≤ 1 + q * -(1 / ((n : ℝ) + 1)) := rpow_one_add_le_one_add_mul_self
      (by rw [neg_le_neg_iff, div_le_one p]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) q0.le q1
    have e1 : 1 + -(1 / ((n : ℝ) + 1)) = n / (n + 1) := by field_simp; ring
    rw [e1, Real.div_rpow (Nat.cast_nonneg n) p.le, div_le_iff₀ (Real.rpow_pos_of_pos p q)] at h1
    have e2 : ((n : ℝ) + 1) ^ (q - 1) = ((n : ℝ) + 1) ^ q / (n + 1) := by rw [Real.rpow_sub p, Real.rpow_one]
    have e3 : (1 + q * -(1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) ^ q = ((n : ℝ) + 1) ^ q - q * (((n : ℝ) + 1) ^ q / (n + 1)) := by ring
    rw [e3] at h1
    rw [e2, le_div_iff₀ q0]
    rw [le_div_iff₀ q0] at ih
    linarith

/-- The same sum over the waves that have come in. -/
theorem entries {S : ℕ → ℝ} {ν s q : ℝ} {n : ℕ} (ν0 : 0 < ν) (S0 : ∀ j, 0 < S j) (hS : ∀ j : ℕ, (j : ℝ) + 1 ≤ ν * S j ^ 2) (s0 : 0 < s) (hn : (n : ℝ) ≤ ν * s ^ 2) (q0 : 0 < q) (q1 : q ≤ 1) :
    ∑ j ∈ Finset.range n, S j ^ (2 * (q - 1)) ≤ ν / q * s ^ (2 * q) := by
  have one : ∀ j, S j ^ (2 * (q - 1)) ≤ ν ^ (1 - q) * ((j : ℝ) + 1) ^ (q - 1) := fun j => by
    have p : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 : ((j : ℝ) + 1) / ν ≤ S j ^ 2 := by rw [div_le_iff₀ ν0]; linarith [hS j]
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ((j : ℝ) + 1) / ν) h1 (by linarith : q - 1 ≤ 0)
    have e : (S j ^ 2) ^ (q - 1) = S j ^ (2 * (q - 1)) := by rw [Real.rpow_mul (S0 j).le]; norm_cast
    rw [e, Real.div_rpow p.le ν0.le] at h2
    refine h2.trans (le_of_eq ?_)
    rw [show 1 - q = -(q - 1) by ring, Real.rpow_neg ν0.le]; field_simp
  calc _ ≤ ∑ j ∈ Finset.range n, ν ^ (1 - q) * ((j : ℝ) + 1) ^ (q - 1) := Finset.sum_le_sum fun j _ => one j
    _ = ν ^ (1 - q) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (q - 1) := by rw [Finset.mul_sum]
    _ ≤ ν ^ (1 - q) * ((ν * s ^ 2) ^ q / q) := by
      refine mul_le_mul_of_nonneg_left ((sum_le q0 q1 n).trans ?_) (by positivity)
      have := Real.rpow_le_rpow (Nat.cast_nonneg n) hn q0.le
      gcongr
    _ = _ := by
      have e : (s ^ 2 : ℝ) ^ q = s ^ (2 * q) := by rw [Real.rpow_mul s0.le]; norm_cast
      have e2 : ν ^ (1 - q) * ν ^ q = ν := by rw [← Real.rpow_add ν0]; simp
      rw [Real.mul_rpow ν0.le (by positivity), e]
      calc _ = ν ^ (1 - q) * ν ^ q * (s ^ (2 * q) / q) := by ring
        _ = _ := by rw [e2]; ring

/-- The waves and the matter. Wave j comes in at the size S j, and e/S² is a bound for its energy there. -/
structure Sea (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  k : ℝ
  r : ℝ
  ν : ℝ
  e : ℝ
  s₀ : ℝ
  H : F →L[ℂ] F
  S : ℕ → ℝ
  q : Bool → ℕ → ℝ → F →L[ℂ] F
  w : ℕ → ℝ → F →L[ℂ] F
  w' : ℕ → ℝ → F →L[ℂ] F

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Sea
variable (W : Sea F)

/-- The bound for the energy of wave j at the size s. -/
noncomputable def c (j : ℕ) (s : ℝ) : ℝ := W.e * W.S j ^ (-(2 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)
/-- The sum of this bound over all sizes from s on. -/
noncomputable def T (j : ℕ) (s : ℝ) : ℝ := 3 * (W.e * W.S j ^ (-(2 / 3) : ℝ)) * s ^ (-(1 / 3) : ℝ)

/-- The same universe with all numbers that the theorem needs. -/
noncomputable def host : Host F where
  k := W.k
  r := W.r
  ε := 3 / 2 * W.e * W.ν
  α := 6 * W.e * W.ν
  β := W.e * Real.sqrt (3 * W.ν)
  η := 3 * W.e
  κ := W.e / W.s₀
  s₀ := W.s₀
  H := W.H
  S := W.S
  count s := ⌊W.ν * s ^ 2⌋₊
  q := W.q
  w := W.w
  w' := W.w'
  c := W.c
  T := W.T

/-- **What is assumed at a fixed shortest wavelength.** Each wave has a quiet state that moves with
    Schrödinger's equation. It does nothing to other waves or to the matter, and it is absent until it comes
    in. Up to the size s at most ν s² waves come in. Nothing is said about the levels of a wave. -/
structure Holds [CompleteSpace F] : Prop where
  s0 : 0 < W.s₀
  k0 : 0 < W.k
  r0 : 0 < W.r
  ν0 : 0 < W.ν
  e0 : 0 ≤ W.e
  along : ∀ σ j, Along (W.q σ j) W.host.Q (W.host.pace σ) W.s₀
  asks : ∀ σ j s, W.s₀ ≤ s → Asks (W.q σ j s)
  centred : ∀ σ j s, W.s₀ ≤ s → Centred (W.q σ j s) (W.w j s)
  selfH : star W.H = W.H
  selfw : ∀ j s, W.s₀ ≤ s → star (W.w j s) = W.w j s
  Hq : ∀ σ j s, W.s₀ ≤ s → Commute W.H (W.q σ j s)
  Hw : ∀ j s, W.s₀ ≤ s → Commute W.H (W.w j s)
  ww : ∀ i j, i ≠ j → ∀ s t, W.s₀ ≤ s → W.s₀ ≤ t → Commute (W.w i s) (W.w j t)
  qw : ∀ σ i j, i ≠ j → ∀ s t, W.s₀ ≤ s → W.s₀ ≤ t → Commute (W.q σ i s) (W.w j t)
  qq : ∀ σ i j, i ≠ j → ∀ s, W.s₀ ≤ s → Commute (W.q σ i s) (W.q σ j s)
  rate : ∀ j s, W.s₀ ≤ s → HasDerivWithinAt (W.w j) (W.w' j s) (Set.Ici W.s₀) s
  late : ∀ j s, W.s₀ ≤ s → s < W.S j → W.w j s = 0
  from_start : ∀ j, W.s₀ ≤ W.S j
  room : ∀ j : ℕ, (j : ℝ) + 1 ≤ W.ν * W.S j ^ 2
  size : ∀ j s, W.S j ≤ s → ‖W.w j s‖ ≤ W.c j s
  size' : ∀ j s, W.S j ≤ s → ‖W.w' j s‖ ≤ W.r / s * W.c j s
  small : 3 / 2 * W.e * W.ν + 1 / (W.k * W.s₀) ^ 2 * ‖W.H‖ ≤ 1 / 2
end Sea

/-- The coupling is small if the waves are weak or few. -/
theorem coupling_is (W : Sea F) : coupling W.host = 36 * W.e * W.ν * (W.k * W.e + 2 * W.r) := by
  unfold coupling; simp only [Sea.host]; ring

variable [CompleteSpace F]

/-- **All numbers that the theorem needs exist at a fixed shortest wavelength.** -/
theorem Sea.Holds.host {W : Sea F} (h : W.Holds) : W.host.Holds := by
  have s0 := h.s0; have k0 := h.k0; have r0 := h.r0; have ν0 := h.ν0; have e0 := h.e0
  have Sp : ∀ j, 0 < W.S j := fun j => s0.trans_le (h.from_start j)
  have pos : ∀ s, W.s₀ ≤ s → 0 < s := fun s hs => s0.trans_le hs
  have c0 : ∀ j s, W.s₀ ≤ s → 0 ≤ W.c j s := fun j s hs => by have := pos s hs; have := Sp j; unfold Sea.c; positivity
  have few : ∀ s, W.s₀ ≤ s → ((⌊W.ν * s ^ 2⌋₊ : ℕ) : ℝ) ≤ W.ν * s ^ 2 := fun s hs => Nat.floor_le (by positivity)
  refine {
    s0 := s0, k0 := k0, r0 := r0, along := h.along, asks := h.asks, centred := h.centred, selfH := h.selfH, selfw := h.selfw, Hq := h.Hq, Hw := h.Hw, ww := h.ww, qw := h.qw, qq := h.qq,
    rate := h.rate, late := h.late, from_start := h.from_start, arrive := ?_, more := ?_, size := ?_, size' := ?_, tail := ?_, tail0 := ?_, dies := ?_, gather := ?_, turn := ?_, sum₁ := ?_, sum₂ := ?_, sum₃ := ?_, β0 := ?_, small := h.small }
  · intro j s hs l
    have h1 : W.ν * s ^ 2 < j + 1 := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.add_le_add_right l 1)
    have h2 : s ^ 2 < W.S j ^ 2 := lt_of_mul_lt_mul_left (h1.trans_le (h.room j)) ν0.le
    exact (pow_lt_pow_iff_left₀ (pos s hs).le (Sp j).le two_ne_zero).mp h2
  · intro s t hs st
    have := pos s hs
    exact Nat.floor_mono (by gcongr)
  · intro j s hs
    rcases le_or_gt (W.S j) s with l | l
    · exact h.size j s l
    · change ‖W.w j s‖ ≤ W.c j s
      rw [h.late j s hs l, norm_zero]; exact c0 j s hs
  · intro j s hs
    rcases le_or_gt (W.S j) s with l | l
    · exact h.size' j s l
    · change ‖W.w' j s‖ ≤ W.r / s * W.c j s
      have := pos s hs; have := c0 j s hs
      have z : W.w' j s = 0 := by
        have d := (h.rate j s hs).congr_of_eventuallyEq (f₁ := fun _ => (0 : F →L[ℂ] F)) (by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds l)] with t ht hl
          exact (h.late j t ht hl).symm) (h.late j s hs l).symm
        exact (uniqueDiffOn_Ici W.s₀ s hs).eq_deriv _ d (hasDerivWithinAt_const _ _ _)
      rw [z, norm_zero]; positivity
  · intro j s hs
    have d := ((power_rate (-(1 / 3)) (pos s hs)).const_mul (3 * (W.e * W.S j ^ (-(2 / 3) : ℝ)))).hasDerivWithinAt (s := Set.Ici W.s₀)
    refine d.congr_deriv ?_
    change _ = -W.c j s
    unfold Sea.c
    rw [show (-(1 / 3) - 1 : ℝ) = -(4 / 3) by norm_num]; ring
  · intro j s hs
    have := pos s hs; have := Sp j
    change 0 ≤ W.T j s
    unfold Sea.T; positivity
  · intro j
    have := (power_dies (by norm_num : (-(1 / 3) : ℝ) < 0)).const_mul (3 * (W.e * W.S j ^ (-(2 / 3) : ℝ)))
    rw [mul_zero] at this; exact this
  · intro j s l
    have p := Sp j
    change W.T j s ≤ 3 * W.e / W.S j
    have h1 : s ^ (-(1 / 3) : ℝ) ≤ W.S j ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos p l (by norm_num)
    have h2 : W.S j ^ (-(2 / 3) : ℝ) * W.S j ^ (-(1 / 3) : ℝ) = (W.S j)⁻¹ := by
      rw [← Real.rpow_add p, ← Real.rpow_neg_one]; norm_num
    unfold Sea.T
    calc _ ≤ 3 * (W.e * W.S j ^ (-(2 / 3) : ℝ)) * W.S j ^ (-(1 / 3) : ℝ) := by gcongr
      _ = 3 * W.e * (W.S j ^ (-(2 / 3) : ℝ) * W.S j ^ (-(1 / 3) : ℝ)) := by ring
      _ = _ := by rw [h2]; ring
  · intro j s hs
    have p := pos s hs
    change s * W.c j s ≤ W.e / W.s₀
    have h1 : W.S j ^ (-(2 / 3) : ℝ) ≤ W.s₀ ^ (-(2 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos s0 (h.from_start j) (by norm_num)
    have h2 : s ^ (-(1 / 3) : ℝ) ≤ W.s₀ ^ (-(1 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos s0 hs (by norm_num)
    have h3 : W.s₀ ^ (-(2 / 3) : ℝ) * W.s₀ ^ (-(1 / 3) : ℝ) = W.s₀⁻¹ := by rw [← Real.rpow_add s0, ← Real.rpow_neg_one]; norm_num
    have h4 : s * s ^ (-(4 / 3) : ℝ) = s ^ (-(1 / 3) : ℝ) := by
      nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add p]; norm_num
    unfold Sea.c
    calc _ = W.e * (W.S j ^ (-(2 / 3) : ℝ) * (s * s ^ (-(4 / 3) : ℝ))) := by ring
      _ ≤ W.e * (W.s₀ ^ (-(2 / 3) : ℝ) * W.s₀ ^ (-(1 / 3) : ℝ)) := by
        rw [h4]; have := Sp j; gcongr
      _ = _ := by rw [h3]; ring
  · intro s hs
    have p := pos s hs
    have E := entries (q := 1 / 6) ν0 Sp h.room p (few s hs) (by norm_num) (by norm_num)
    have e1 : s ^ (-(4 / 3) : ℝ) * s ^ (2 * (1 / 6) : ℝ) = s⁻¹ := by rw [← Real.rpow_add p, ← Real.rpow_neg_one]; norm_num
    change ∑ j ∈ Finset.range ⌊W.ν * s ^ 2⌋₊, W.c j s / W.S j ≤ 6 * W.e * W.ν / s
    calc _ = W.e * s ^ (-(4 / 3) : ℝ) * ∑ j ∈ Finset.range ⌊W.ν * s ^ 2⌋₊, W.S j ^ (2 * (1 / 6 - 1) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have e : W.S j ^ (2 * (1 / 6 - 1) : ℝ) = W.S j ^ (-(2 / 3) : ℝ) / W.S j := by
            rw [show (2 * (1 / 6 - 1) : ℝ) = -(2 / 3) - 1 by norm_num, Real.rpow_sub (Sp j), Real.rpow_one]
          rw [e]; unfold Sea.c; ring
      _ ≤ W.e * s ^ (-(4 / 3) : ℝ) * (W.ν / (1 / 6) * s ^ (2 * (1 / 6) : ℝ)) := mul_le_mul_of_nonneg_left E (by positivity)
      _ = 6 * W.e * W.ν * (s ^ (-(4 / 3) : ℝ) * s ^ (2 * (1 / 6) : ℝ)) := by ring
      _ = _ := by rw [e1]; ring
  · intro s hs
    have p := pos s hs
    have E := entries (q := 1 / 3) ν0 Sp h.room p (few s hs) (by norm_num) (by norm_num)
    have e1 : s ^ (-(4 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ) * s ^ (2 * (1 / 3) : ℝ) = (s ^ 2)⁻¹ := by
      rw [← Real.rpow_add p, ← Real.rpow_add p, ← Real.rpow_natCast s 2, ← Real.rpow_neg p.le]; norm_num
    change ∑ j ∈ Finset.range ⌊W.ν * s ^ 2⌋₊, W.c j s ^ 2 ≤ (W.e * Real.sqrt (3 * W.ν) / s) ^ 2
    calc _ = W.e ^ 2 * (s ^ (-(4 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)) * ∑ j ∈ Finset.range ⌊W.ν * s ^ 2⌋₊, W.S j ^ (2 * (1 / 3 - 1) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have e : W.S j ^ (2 * (1 / 3 - 1) : ℝ) = W.S j ^ (-(2 / 3) : ℝ) * W.S j ^ (-(2 / 3) : ℝ) := by rw [← Real.rpow_add (Sp j)]; norm_num
          rw [e]; unfold Sea.c; ring
      _ ≤ W.e ^ 2 * (s ^ (-(4 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ)) * (W.ν / (1 / 3) * s ^ (2 * (1 / 3) : ℝ)) := mul_le_mul_of_nonneg_left E (by positivity)
      _ = 3 * W.e ^ 2 * W.ν * (s ^ (-(4 / 3) : ℝ) * s ^ (-(4 / 3) : ℝ) * s ^ (2 * (1 / 3) : ℝ)) := by ring
      _ = _ := by rw [e1, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  · intro s hs
    have p := pos s hs
    have E := entries (q := 2 / 3) ν0 Sp h.room p (few s hs) (by norm_num) (by norm_num)
    have e1 : s ^ (-(4 / 3) : ℝ) * s ^ (2 * (2 / 3) : ℝ) = 1 := by rw [← Real.rpow_add p]; norm_num
    change ∑ j ∈ Finset.range ⌊W.ν * s ^ 2⌋₊, W.c j s ≤ 3 / 2 * W.e * W.ν
    calc _ = W.e * s ^ (-(4 / 3) : ℝ) * ∑ j ∈ Finset.range ⌊W.ν * s ^ 2⌋₊, W.S j ^ (2 * (2 / 3 - 1) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show (2 * (2 / 3 - 1) : ℝ) = -(2 / 3) by norm_num]; unfold Sea.c; ring
      _ ≤ W.e * s ^ (-(4 / 3) : ℝ) * (W.ν / (2 / 3) * s ^ (2 * (2 / 3) : ℝ)) := mul_le_mul_of_nonneg_left E (by positivity)
      _ = 3 / 2 * W.e * W.ν * (s ^ (-(4 / 3) : ℝ) * s ^ (2 * (2 / 3) : ℝ)) := by ring
      _ = _ := by rw [e1, mul_one]
  · change 0 ≤ W.e * Real.sqrt (3 * W.ν)
    positivity

/-- **One time for ever at a fixed shortest wavelength, for waves of any kind.** The waves come in for ever, as many of them as
    the volume has room for. For every solution there are a size s₂ and a number D such that wave j
    leaves its quiet state by at most D/S j at all later sizes, and every quantity of the matter and of the
    first m waves that Schrödinger's equation carries along has a mean that goes to a limit. -/
theorem for_ever {W : Sea F} (h : W.Holds) (c : 36 * W.e * W.ν * (W.k * W.e + 2 * W.r) < 1) {x y : ℝ → F} {s₁ : ℝ} (S : Solves W.host x y s₁) {o : ℕ} (still : Still W.host x y s₁ o) :
    ∃ s₂, s₁ ≤ s₂ ∧ ∃ D, 0 ≤ D ∧ (∀ σ s, s₂ ≤ s → ‖side x y σ s‖ ≤ D ∧ ‖W.host.K s (side x y σ s)‖ ≤ D / s) ∧ (∀ σ j s, s₂ ≤ s → ‖W.q σ j s (side x y σ s)‖ ≤ D / W.S j) ∧
      ∀ σ A a m, Along A W.host.Q (W.host.pace σ) W.s₀ → (∀ s, W.s₀ ≤ s → ‖A s‖ ≤ a) → (∀ j s, W.s₀ ≤ s → m ≤ j → Commute (A s) (W.w j s)) →
        ∃ L : ℂ, ∃ Λ : ℝ, ∀ s, s₂ ≤ s → ‖inner ℂ (side x y σ s) (A s (side x y σ s)) - L‖ ≤ Λ * s ^ (-(1 / 3) : ℝ) := by
  have H := h.host
  obtain ⟨s₂, l, D, D0, h1, h2, h3⟩ := one_time H (by rw [coupling_is]; exact c) S still
  refine ⟨s₂, l, D, D0, h1, h2, fun σ A a m aA nA cA => ?_⟩
  have p : 0 < s₂ := h.s0.trans_le (S.start.trans l)
  obtain ⟨Λ, Λ0, f⟩ := of_matter_and_waves H m aA nA cA
  obtain ⟨L, hL⟩ := h3 σ A a _ _ f
  have a0 := f.c0
  have h0 := heat0 W.host
  set P := ∑ j ∈ Finset.range m, 3 * (W.e * W.S j ^ (-(2 / 3) : ℝ)) with hP
  have P0 : 0 ≤ P := Finset.sum_nonneg fun j _ => by have := h.e0; have := h.s0.trans_le (h.from_start j); positivity
  refine ⟨L, D * a * (Λ * (P + heat W.host * s₂ ^ (-(2 / 3) : ℝ)) + s₂ ^ (-(2 / 3) : ℝ)), fun s hs => (hL s hs).trans ?_⟩
  have sp := p.trans_le hs
  have e : 1 / s = s ^ (-(2 / 3) : ℝ) * s ^ (-(1 / 3) : ℝ) := by rw [← Real.rpow_add sp, one_div, ← Real.rpow_neg_one]; norm_num
  have e' : s⁻¹ = s ^ (-(2 / 3) : ℝ) * s ^ (-(1 / 3) : ℝ) := by rw [← e, one_div]
  have le : s ^ (-(2 / 3) : ℝ) ≤ s₂ ^ (-(2 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos p hs (by norm_num)
  have t : ∑ j ∈ Finset.range m, W.host.T j s = P * s ^ (-(1 / 3) : ℝ) := by rw [hP, Finset.sum_mul]; rfl
  rw [t, e, e']
  calc _ ≤ D * a * (Λ * (P * s ^ (-(1 / 3) : ℝ) + heat W.host * (s₂ ^ (-(2 / 3) : ℝ) * s ^ (-(1 / 3) : ℝ))) + s₂ ^ (-(2 / 3) : ℝ) * s ^ (-(1 / 3) : ℝ)) := by gcongr
    _ = _ := by ring

#print axioms sum_le
#print axioms entries
#print axioms coupling_is
#print axioms Sea.Holds.host
#print axioms for_ever
end Wavelength
