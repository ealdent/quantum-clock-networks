import Damped

/- **The law for waves and clocks that bend space.** The clocks rest on the axis, at any distances from it, and far away. A clock on the axis takes a part of the full angle that may be large, and so does a clock far away. Einstein's equation for the whole says: the angle that the clocks near the axis leave, times the factor `e ^ (-E)` of the waves, is the angle that is left in the end plus the part of the clocks far away. The file writes this equation in logarithms, as the condition that one operator is zero. This operator is the energy of the waves plus a bounded operator for the clocks. The file shows what it does at large scales: each clock shows its own time in a spacetime that is bent by the heavy clocks as well. -/
namespace Loaded
open Swaps hiding turn
open Mirror Weave Entries Glide Evolve Faithful Regained Adjoined Paced Applied Clocks Proper Superposed Joined Capped Total Smallest Weighing
open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

section log
/-- How far a logarithm is from the first term of its series. -/
theorem log_below {y : ℝ} (h : |y| ≤ 1 / 2) : |-Real.log (1 - y) - y| ≤ 2 * y ^ 2 := by
  have b := abs_le.mp h
  have p : 0 < 1 - y := by linarith [b.2]
  have u := Real.log_le_sub_one_of_pos p
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at l
  have e : (1 - y)⁻¹ - 1 = y + y ^ 2 / (1 - y) := by field_simp; ring
  have f : y ^ 2 / (1 - y) ≤ 2 * y ^ 2 := by
    rw [div_le_iff₀ p]
    nlinarith [sq_nonneg y, b.2]
  rw [e] at l
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg y]

theorem log_above {z : ℝ} (h : 0 ≤ z) : |Real.log (1 + z) - z| ≤ z ^ 2 := by
  have p : 0 < 1 + z := by linarith
  have u := Real.log_le_sub_one_of_pos p
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at l
  have e : (1 + z)⁻¹ - 1 = -z + z ^ 2 / (1 + z) := by field_simp; ring
  have f : z ^ 2 / (1 + z) ≤ z ^ 2 := div_le_self (sq_nonneg z) (by linarith)
  rw [e] at l
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg z]

/-- The logarithm does not change more than its argument, above one. -/
theorem log_apart {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.log (1 + a) - Real.log (1 + b)| ≤ |a - b| := by
  have one : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → Real.log (1 + a) - Real.log (1 + b) ≤ |a - b| := fun {a b} ha hb => by
    have p : 0 < 1 + a := by linarith
    have q : 0 < 1 + b := by linarith
    rw [← Real.log_div p.ne' q.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos p q)).trans ?_
    rw [show (1 + a) / (1 + b) - 1 = (a - b) / (1 + b) by field_simp; ring]
    refine (div_le_div_of_nonneg_right (le_abs_self _) q.le).trans (div_le_self (abs_nonneg _) (by linarith))
  rw [abs_le]
  constructor
  · have := one hb ha
    rw [abs_sub_comm] at this
    linarith
  · exact one ha hb
end log

section taken
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- What the clocks take, in logarithms: `-c log (q - A / c)`. Here `q` is what the rest masses on the axis leave of the full angle, and `A / c` is what the energies above the rest masses take. -/
noncomputable def taken (q c : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H := apply (fun x => ((-(c * Real.log (q - x / c)) : ℝ) : ℂ)) A

theorem taken_self (q c : ℝ) (A : H →L[ℂ] H) : IsSelfAdjoint (taken q c A) := by
  rw [IsSelfAdjoint, taken, apply, ← cfc_star]
  exact congrArg (fun f => cfc f _) (funext fun z => Complex.conj_ofReal _)

/-- **For small energies the clocks add up**, each with its own rate. -/
theorem taken_near {q c a : ℝ} (q0 : 0 < q) (c0 : 0 < c) (a0 : 0 ≤ a) (small : 2 * a ≤ q * c) {A : H →L[ℂ] H} (sA : IsSelfAdjoint A) (nA : ‖A‖ ≤ a) : ‖taken q c A - (((-(c * Real.log q) : ℝ) : ℂ) • 1 + ((q⁻¹ : ℝ) : ℂ) • A)‖ ≤ 2 * a ^ 2 / (q ^ 2 * c) := by
  have nr : IsStarNormal A := sA.isStarNormal
  have val : ∀ z ∈ spectrum ℂ A, z = z.re ∧ |z.re| ≤ a := fun z hz => by
    refine ⟨sA.mem_spectrum_eq_re hz, (Complex.abs_re_le_norm z).trans ?_⟩
    refine (spectrum.norm_le_norm_mul_of_mem hz).trans ((mul_le_mul nA ContinuousLinearMap.norm_id_le (norm_nonneg _) a0).trans_eq (mul_one _))
  have pos : ∀ z ∈ spectrum ℂ A, 0 < q - z.re / c := fun z hz => by
    have h := (abs_le.mp (val z hz).2).2
    have : z.re / c ≤ q / 2 := by rw [div_le_iff₀ c0]; linarith
    linarith
  have c1 : ContinuousOn (fun z : ℂ => ((-(c * Real.log (q - z.re / c)) : ℝ) : ℂ)) (spectrum ℂ A) :=
    Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun z hz => (pos z hz).ne')).neg)
  have e : ((-(c * Real.log q) : ℝ) : ℂ) • 1 + ((q⁻¹ : ℝ) : ℂ) • A = cfc (fun z : ℂ => ((-(c * Real.log q) : ℝ) : ℂ) + ((q⁻¹ : ℝ) : ℂ) * z) A := by
    rw [cfc_const_add _ _ A (by fun_prop), cfc_const_mul_id _ A, Algebra.algebraMap_eq_smul_one]
  rw [e, taken, apply, ← cfc_sub _ _ A c1 (by fun_prop)]
  refine norm_cfc_le (by positivity) fun z hz => ?_
  obtain ⟨re, b⟩ := val z hz
  set x := z.re
  let y := x / (q * c)
  have hy : |y| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (mul_pos q0 c0), div_le_iff₀ (mul_pos q0 c0)]
    linarith
  have lg : Real.log (q - x / c) = Real.log q + Real.log (1 - y) := by
    rw [← Real.log_mul q0.ne' (by linarith [(abs_le.mp hy).2])]
    congr 1
    simp only [y]
    field_simp
  have s : ((-(c * Real.log (q - x / c)) : ℝ) : ℂ) - (((-(c * Real.log q) : ℝ) : ℂ) + ((q⁻¹ : ℝ) : ℂ) * z) = ((c * (-Real.log (1 - y) - y) : ℝ) : ℂ) := by
    rw [re, lg]
    have t : q⁻¹ * x = c * y := by simp only [y]; field_simp
    rw [← Complex.ofReal_mul, t]
    push_cast
    ring
  rw [s, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos c0]
  refine (mul_le_mul_of_nonneg_left (log_below hy) c0.le).trans ?_
  have t : c * (2 * y ^ 2) = 2 * |x| ^ 2 / (q ^ 2 * c) := by rw [sq_abs]; simp only [y]; field_simp
  rw [t]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) b 2) (by norm_num)) (by positivity)
end taken

/-- A clock rests on the axis, at a distance from it, or far away from all waves. -/
inductive Station
  | axis
  | out (ρ : ℝ)
  | away

namespace Station
/-- What a clock at this place takes of the angle near the axis, for each unit of its energy: on the axis one, and at a distance the rate of time there, as an operator. -/
noncomputable def seat {b : ℝ} (hb : 1 / 2 < b) (N : ℕ) (Λ Q c : ℝ) : Station → Space →L[ℂ] Space
  | axis => 1
  | out ρ => pointer hb N Λ Q ρ c
  | away => 0

/-- What it takes far away. -/
def remote : Station → ℝ
  | axis => 0
  | out _ => 0
  | away => 1

/-- **The rate of a clock in the bent spacetime.** The number `q` is what the rest masses on the axis leave of the full angle there, and `E` is the energy of the waves. At a distance this is the rate of the proper time. On the axis and far away it is the area that a unit step along the axis sweeps. -/
noncomputable def pace (H γ : ℝ → ℝ → ℝ) (q E : ℝ) : Station → ℝ → ℝ
  | axis, _ => q⁻¹
  | out ρ, t => q⁻¹ * swift H γ ρ t
  | away, _ => q⁻¹ * Real.exp E

/-- What a clock at this place shows after the time `T`. -/
noncomputable def shown (H γ : ℝ → ℝ → ℝ) (q E : ℝ) (p : Station) (T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, pace H γ q E p t

/-- The distance is a distance. -/
def Good : Station → Prop
  | axis => True
  | out ρ => 0 < ρ
  | away => True
end Station
open Station

section seats
variable {b : ℝ} (hb : 1 / 2 < b)

theorem seat_self (N : ℕ) (Λ Q c : ℝ) : ∀ p : Station, IsSelfAdjoint (seat hb N Λ Q c p)
  | axis => IsSelfAdjoint.one _
  | out _ => cap_self Q _
  | away => IsSelfAdjoint.zero _

theorem seat_le (N : ℕ) (Λ : ℝ) {Q : ℝ} (Q1 : 1 ≤ Q) (c : ℝ) : ∀ p : Station, ‖seat hb N Λ Q c p‖ ≤ Q
  | axis => ContinuousLinearMap.norm_id_le.trans Q1
  | out _ => cap_le (zero_le_one.trans Q1) _
  | away => by rw [seat, norm_zero]; exact zero_le_one.trans Q1

theorem remote_nonneg : ∀ p : Station, 0 ≤ remote p
  | axis => le_rfl
  | out _ => le_rfl
  | away => zero_le_one

variable {H γ : ℝ → ℝ → ℝ} {q E : ℝ}

theorem pace_pos (q0 : 0 < q) : ∀ (p : Station) (t : ℝ), 0 < pace H γ q E p t
  | axis, _ => inv_pos.mpr q0
  | out _, _ => mul_pos (inv_pos.mpr q0) (Real.exp_pos _)
  | away, _ => mul_pos (inv_pos.mpr q0) (Real.exp_pos _)

theorem pace_flows (smooth : ∀ {ρ : ℝ}, 0 < ρ → Continuous fun τ => H τ ρ + γ τ ρ) : ∀ p : Station, Good p → Continuous (pace H γ q E p)
  | axis, _ => continuous_const
  | out _, h => continuous_const.mul (swift_continuous (smooth h))
  | away, _ => continuous_const

theorem shown_rate (smooth : ∀ {ρ : ℝ}, 0 < ρ → Continuous fun τ => H τ ρ + γ τ ρ) {p : Station} (h : Good p) (T : ℝ) : HasDerivAt (shown H γ q E p) (pace H γ q E p T) T := by
  have c := pace_flows (q := q) (E := E) smooth p h
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem shown_start (p : Station) : shown H γ q E p 0 = 0 := intervalIntegral.integral_same

variable {L : Type*} [Fintype L] {m : ℕ}

/-- What the energies above the rest masses take near the axis. -/
noncomputable def near (ε : Fin m → ℝ) (p : Fin m → Station) (N : ℕ) (Λ Q c : ℝ) : Space →L[ℂ] Space := ∑ j, (ε j : ℂ) • seat hb N Λ Q c (p j)

/-- What they take far away. -/
noncomputable def beyond (ε : Fin m → ℝ) (p : Fin m → Station) : ℝ := ∑ j, ε j * remote (p j)

theorem near_self (ε : Fin m → ℝ) (p : Fin m → Station) (N : ℕ) (Λ Q c : ℝ) : IsSelfAdjoint (near hb ε p N Λ Q c) :=
  Finset.sum_induction _ IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero _) fun j _ => IsSelfAdjoint.smul (show IsSelfAdjoint ((ε j : ℝ) : ℂ) from Complex.conj_ofReal _) (seat_self hb N Λ Q c _)

theorem near_le (ε : Fin m → ℝ) (p : Fin m → Station) (N : ℕ) (Λ : ℝ) {Q : ℝ} (Q1 : 1 ≤ Q) (c : ℝ) : ‖near hb ε p N Λ Q c‖ ≤ (∑ j, |ε j|) * Q := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (seat_le hb N Λ Q1 c _) (abs_nonneg _)

/-- **The operator of the clocks**, for clocks with fixed energies. The number `w` is what is left of the full angle in the end, together with the rest masses far away. -/
noncomputable def held (q w : ℝ) (ε : Fin m → ℝ) (p : Fin m → Station) (N : ℕ) (Λ Q c : ℝ) : Space →L[ℂ] Space := taken q c (near hb ε p N Λ Q c) + ((c * Real.log (w + beyond ε p / c) : ℝ) : ℂ) • 1

theorem held_self (q w : ℝ) (ε : Fin m → ℝ) (p : Fin m → Station) (N : ℕ) (Λ Q c : ℝ) : IsSelfAdjoint (held hb q w ε p N Λ Q c) :=
  (taken_self q c _).add (IsSelfAdjoint.smul (show IsSelfAdjoint ((c * Real.log (w + beyond ε p / c) : ℝ) : ℂ) from Complex.conj_ofReal _) (IsSelfAdjoint.one _))

/-- The motion of the whole for a given number `w`. -/
noncomputable def moving (q w : ℝ) (ε : L → Fin m → ℝ) (p : Fin m → Station) (N : ℕ) (Λ Q c : ℝ) : Motion (World L) := side fun l => (waves c).join (held hb q w (ε l) p N Λ Q c) (held_self hb q w (ε l) p N Λ Q c)

/-- **The law of the whole.** The rest masses on the axis leave the part `q` of the full angle. In the end the part `u` is left, and the clocks far away have rest masses that take the part `ν`. For each value of the energies of the clocks the law is the motion that is driven by `c` times `E - log (q - A / c) + log (u + ν + f / c)`. Here `A` and `f` are what the energies above the rest masses take near the axis and far away. If this operator is zero, Einstein's equation `e ^ (-E) (q - A / c) = u + ν + f / c` holds for the whole. -/
noncomputable def law (q u ν : ℝ) (ε : L → Fin m → ℝ) (p : Fin m → Station) (N : ℕ) (Λ Q c : ℝ) : Motion (World L) := moving hb q (u + ν) ε p N Λ Q c

/-- **What drives the law.** -/
theorem law_energy (q u ν : ℝ) (ε : L → Fin m → ℝ) (p : Fin m → Station) (N : ℕ) (Λ Q c : ℝ) (s : L → Waves) : HasDerivAt (fun t => (law hb q u ν ε p N Λ Q c).go t (WithLp.toLp 2 fun l => into (s l)))
    (WithLp.toLp 2 fun l => -Complex.I • ((c : ℂ) • energy (s l) + (taken q c (near hb (ε l) p N Λ Q c) (into (s l)) + ((c * Real.log (u + ν + beyond (ε l) p / c) : ℝ) : ℂ) • into (s l)))) 0 := by
  have one : ∀ l, HasDerivAt (fun t => ((waves c).join (held hb q (u + ν) (ε l) p N Λ Q c) (held_self hb q (u + ν) (ε l) p N Λ Q c)).go t (into (s l))) (-Complex.I • ((c : ℂ) • energy (s l) + held hb q (u + ν) (ε l) p N Λ Q c (into (s l)))) 0 := fun l => by
    have w : HasDerivAt (fun t => (waves c).go t (into (s l))) (-Complex.I • ((c : ℂ) • energy (s l))) 0 := by
      have a : HasDerivAt (fun t : ℝ => c * t) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      have h := HasDerivAt.scomp (0 : ℝ) (g₁ := fun t => time t (into (s l))) (h := fun t : ℝ => c * t) (g₁' := -Complex.I • energy (s l)) (by show HasDerivAt _ _ (c * 0); rw [mul_zero]; exact moves (s l)) a
      refine h.congr_deriv ?_
      rw [← Complex.coe_smul, smul_comm]
    exact (waves c).join_energy (held hb q (u + ν) (ε l) p N Λ Q c) (held_self hb q (u + ν) (ε l) p N Λ Q c) w
  rw [hasDerivAt_iff_tendsto_slope]
  have all := tendsto_pi_nhds.mpr fun l => hasDerivAt_iff_tendsto_slope.mp (one l)
  exact ((PiLp.continuous_toLp 2 fun _ : L => Space).tendsto _).comp all

/-- **At large scales the operator of the clocks is linear in their energies.** Here the part `w` is the one that Einstein's equation gives for the rest masses alone. -/
theorem held_near {q c a : ℝ} (E : ℝ) (q0 : 0 < q) (c0 : 0 < c) {ε : Fin m → ℝ} (ε0 : ∀ j, 0 ≤ ε j) (p : Fin m → Station) (N : ℕ) (Λ : ℝ) {Q : ℝ} (Q1 : 1 ≤ Q) (hA : (∑ j, |ε j|) * Q ≤ a) (small : 2 * a ≤ q * c) :
    ‖held hb q (q * Real.exp (-E)) ε p N Λ Q c - (((-(c * E) + beyond ε p * (q⁻¹ * Real.exp E) : ℝ) : ℂ) • 1 + ((q⁻¹ : ℝ) : ℂ) • near hb ε p N Λ Q c)‖ ≤ (2 * a ^ 2 / q ^ 2 + (beyond ε p * (q⁻¹ * Real.exp E)) ^ 2) / c := by
  have a0 : 0 ≤ a := le_trans (mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) (by linarith)) hA
  have t := taken_near q0 c0 a0 small (near_self hb ε p N Λ Q c) ((near_le hb ε p N Λ Q1 c).trans hA)
  set f := beyond ε p
  have f0 : 0 ≤ f := Finset.sum_nonneg fun j _ => mul_nonneg (ε0 j) (remote_nonneg _)
  set k := q⁻¹ * Real.exp E
  have k0 : 0 ≤ k := by positivity
  have z0 : 0 ≤ f * k / c := by positivity
  have lg : c * Real.log (q * Real.exp (-E) + f / c) = c * Real.log q - c * E + c * Real.log (1 + f * k / c) := by
    have e : q * Real.exp (-E) + f / c = q * Real.exp (-E) * (1 + f * k / c) := by
      simp only [k]
      rw [Real.exp_neg]
      field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul q0.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have s : held hb q (q * Real.exp (-E)) ε p N Λ Q c - (((-(c * E) + f * k : ℝ) : ℂ) • 1 + ((q⁻¹ : ℝ) : ℂ) • near hb ε p N Λ Q c) = (taken q c (near hb ε p N Λ Q c) - (((-(c * Real.log q) : ℝ) : ℂ) • 1 + ((q⁻¹ : ℝ) : ℂ) • near hb ε p N Λ Q c)) + ((c * (Real.log (1 + f * k / c) - f * k / c) : ℝ) : ℂ) • 1 := by
    have g : c * (Real.log (1 + f * k / c) - f * k / c) = c * Real.log (q * Real.exp (-E) + f / c) + -(c * Real.log q) - (-(c * E) + f * k) := by
      rw [lg]
      field_simp
      ring
    have h : ((c * (Real.log (1 + f * k / c) - f * k / c) : ℝ) : ℂ) = ((c * Real.log (q * Real.exp (-E) + f / c) : ℝ) : ℂ) + ((-(c * Real.log q) : ℝ) : ℂ) - ((-(c * E) + f * k : ℝ) : ℂ) := by rw [g, Complex.ofReal_sub, Complex.ofReal_add]
    rw [held, h, sub_smul, add_smul]
    abel
  rw [s]
  refine (norm_add_le _ _).trans ((add_le_add t ?_).trans_eq (b := 2 * a ^ 2 / (q ^ 2 * c) + (f * k) ^ 2 / c) (by rw [add_div, div_div]))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos c0]
  refine (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)).trans ?_
  rw [mul_one]
  refine (mul_le_mul_of_nonneg_left (log_above z0) c0.le).trans_eq ?_
  field_simp
end seats

section state
variable {u : ℝ → Waves} {M : Bool → Bool → ℝ → ℂ} {E : ℝ} {H γ : ℝ → ℝ → ℝ} (g : Known u M E H γ) {b : ℝ} (hb : 1 / 2 < b) {q : ℝ} (q0 : 0 < q)

/-- How far a clock at this place is from its rate in general relativity, at the time `s`. -/
noncomputable def miss (u : ℝ → Waves) (H γ : ℝ → ℝ → ℝ) (N : ℕ) (Λ Q c : ℝ) : Station → ℝ → ℝ
  | axis, _ => 0
  | out ρ, s => ‖(waves c).seen (pointer hb N Λ Q ρ c) s (unit u c) - (swift H γ ρ s : ℂ) • unit u c‖
  | away, _ => 0

theorem miss_flows (smooth : ∀ {ρ : ℝ}, 0 < ρ → Continuous fun τ => H τ ρ + γ τ ρ) (N : ℕ) (Λ Q c : ℝ) : ∀ p : Station, Good p → Continuous (miss hb u H γ N Λ Q c p)
  | axis, _ => continuous_const
  | out _, h => (((waves c).seen_flows _ continuous_const).sub ((Complex.continuous_ofReal.comp (swift_continuous (smooth h))).smul continuous_const)).norm
  | away, _ => continuous_const

theorem miss_nonneg (N : ℕ) (Λ Q c : ℝ) : ∀ (p : Station) (s : ℝ), 0 ≤ miss hb u H γ N Λ Q c p s
  | axis, _ => le_rfl
  | out _, _ => norm_nonneg _
  | away, _ => le_rfl

/-- **What one clock adds at the time `s`**: its energy times its rate in the bent spacetime, up to the miss. -/
theorem miss_is (N : ℕ) (Λ Q c s : ℝ) : ∀ p : Station, ‖((q⁻¹ : ℝ) : ℂ) • (waves c).seen (seat hb N Λ Q c p) s (unit u c) + ((remote p * (q⁻¹ * Real.exp E) : ℝ) : ℂ) • unit u c - (pace H γ q E p s : ℂ) • unit u c‖ = |q⁻¹| * miss hb u H γ N Λ Q c p s
  | axis => by
    have e : (waves c).seen (seat hb N Λ Q c axis) s (unit u c) = unit u c := (waves c).back' s _
    rw [e, remote, zero_mul, Complex.ofReal_zero, zero_smul, add_zero, Station.pace, sub_self, norm_zero, miss, mul_zero]
  | out ρ => by
    rw [remote, zero_mul, Complex.ofReal_zero, zero_smul, add_zero, Station.pace, Complex.ofReal_mul, ← smul_smul, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rfl
  | away => by
    have e : (waves c).seen (seat hb N Λ Q c away) s (unit u c) = 0 := map_zero ((waves c).go (-s))
    rw [e, smul_zero, zero_add, remote, one_mul, Station.pace, sub_self, norm_zero, miss, mul_zero]

include g in
theorem miss_small {T Q : ℝ} (T0 : 0 ≤ T) {η : ℝ} (η0 : 0 < η) : ∀ p : Station, Good p → (∀ ρ, p = out ρ → ∀ s ∈ Set.Icc 0 T, swift H γ ρ s ≤ Q) → ∀ᶠ N : ℕ in atTop, ∀ᶠ Λ : ℕ in atTop, ∀ᶠ c in atTop, ∫ s in (0 : ℝ)..T, miss hb u H γ N Λ Q c p s ≤ η
  | axis, _, _ => Eventually.of_forall fun N => Eventually.of_forall fun Λ => Eventually.of_forall fun c => by simp only [miss, intervalIntegral.integral_zero]; exact η0.le
  | out ρ, h, hQ => along hb g h T0 (hQ ρ rfl) η0
  | away, _, _ => Eventually.of_forall fun N => Eventually.of_forall fun Λ => Eventually.of_forall fun c => by simp only [miss, intervalIntegral.integral_zero]; exact η0.le

variable {m : ℕ} {p : Fin m → Station} (good : ∀ j, Good (p j))

/-- The error of the operator of the clocks, at the time `s`. -/
theorem held_seen {c a Q : ℝ} (c0 : 0 < c) {ε : Fin m → ℝ} (ε0 : ∀ j, 0 ≤ ε j) (N : ℕ) (Λ : ℝ) (Q1 : 1 ≤ Q) (hA : (∑ j, |ε j|) * Q ≤ a) (small : 2 * a ≤ q * c) (one : ‖unit u c‖ = 1) (q0 : 0 < q) (s : ℝ) :
    ‖(waves c).seen (held hb q (q * Real.exp (-E)) ε p N Λ Q c) s (unit u c) - ((-(c * E) + ∑ j, ε j * pace H γ q E (p j) s : ℝ) : ℂ) • unit u c‖ ≤ (2 * a ^ 2 / q ^ 2 + (beyond ε p * (q⁻¹ * Real.exp E)) ^ 2) / c + ∑ j, ε j * (|q⁻¹| * miss hb u H γ N Λ Q c (p j) s) := by
  set v := unit u c
  set B := held hb q (q * Real.exp (-E)) ε p N Λ Q c
  set B' := ((-(c * E) + beyond ε p * (q⁻¹ * Real.exp E) : ℝ) : ℂ) • (1 : Space →L[ℂ] Space) + ((q⁻¹ : ℝ) : ℂ) • near hb ε p N Λ Q c
  have near' := held_near hb E q0 c0 ε0 p N Λ Q1 hA small
  have first : ‖(waves c).seen B s v - (waves c).seen B' s v‖ ≤ (2 * a ^ 2 / q ^ 2 + (beyond ε p * (q⁻¹ * Real.exp E)) ^ 2) / c := by
    have e : (waves c).seen B s v - (waves c).seen B' s v = (waves c).seen (B - B') s v := by simp only [Motion.seen, ContinuousLinearMap.sub_apply, map_sub]
    rw [e]
    refine ((waves c).seen_le _ s v).trans ?_
    rw [one, mul_one]
    exact near'
  have second : (waves c).seen B' s v - ((-(c * E) + ∑ j, ε j * pace H γ q E (p j) s : ℝ) : ℂ) • v = ∑ j, (ε j : ℂ) • (((q⁻¹ : ℝ) : ℂ) • (waves c).seen (seat hb N Λ Q c (p j)) s v + ((remote (p j) * (q⁻¹ * Real.exp E) : ℝ) : ℂ) • v - (pace H γ q E (p j) s : ℂ) • v) := by
    have e1 : (waves c).seen B' s v = ((-(c * E) + beyond ε p * (q⁻¹ * Real.exp E) : ℝ) : ℂ) • v + ((q⁻¹ : ℝ) : ℂ) • ∑ j, (ε j : ℂ) • (waves c).seen (seat hb N Λ Q c (p j)) s v := by
      simp only [Motion.seen, B', near, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.sum_apply, map_add, map_smul, map_sum]
      rw [(waves c).back']
    rw [e1, beyond]
    simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, ← Finset.sum_smul]
    have c1 : ∑ j, (ε j : ℂ) * ((remote (p j) * (q⁻¹ * Real.exp E) : ℝ) : ℂ) = (((∑ j, ε j * remote (p j)) * (q⁻¹ * Real.exp E) : ℝ) : ℂ) := by
      rw [Finset.sum_mul]
      push_cast
      exact Finset.sum_congr rfl fun j _ => by ring
    have c2 : ∑ j, (ε j : ℂ) * (pace H γ q E (p j) s : ℂ) = ((∑ j, ε j * pace H γ q E (p j) s : ℝ) : ℂ) := by push_cast; rfl
    have c3 : ∑ j, (((q⁻¹ : ℝ) : ℂ) * (ε j : ℂ)) • (waves c).seen (seat hb N Λ Q c (p j)) s v = ∑ j, ((ε j : ℂ) * ((q⁻¹ : ℝ) : ℂ)) • (waves c).seen (seat hb N Λ Q c (p j)) s v := Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    rw [c1, c2, c3, Complex.ofReal_add, Complex.ofReal_add, add_smul, add_smul]
    abel
  have bound := norm_sum_le Finset.univ fun j => (ε j : ℂ) • (((q⁻¹ : ℝ) : ℂ) • (waves c).seen (seat hb N Λ Q c (p j)) s v + ((remote (p j) * (q⁻¹ * Real.exp E) : ℝ) : ℂ) • v - (pace H γ q E (p j) s : ℂ) • v)
  rw [← second] at bound
  have terms : ∀ j, ‖(ε j : ℂ) • (((q⁻¹ : ℝ) : ℂ) • (waves c).seen (seat hb N Λ Q c (p j)) s v + ((remote (p j) * (q⁻¹ * Real.exp E) : ℝ) : ℂ) • v - (pace H γ q E (p j) s : ℂ) • v)‖ = ε j * (|q⁻¹| * miss hb u H γ N Λ Q c (p j) s) := fun j => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ε0 j), miss_is]
  simp only [terms] at bound
  calc _ = ‖((waves c).seen B s v - (waves c).seen B' s v) + ((waves c).seen B' s v - ((-(c * E) + ∑ j, ε j * pace H γ q E (p j) s : ℝ) : ℂ) • v)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add first bound)
variable {L : Type*} [Fintype L]
include g good q0

/-- **The clocks show their times in the bent spacetime.** The law that belongs to the rest masses drives the whole. After any time until `T` each clock shows the time that belongs to its place in the spacetime that the waves and the rest masses bend together. The waves go on by themselves. -/
theorem moving_near (ε : L → Fin m → ℝ) (ε0 : ∀ l j, 0 ≤ ε l j) (φ : L → ℂ) {T Q : ℝ} (T0 : 0 ≤ T) (Q1 : 1 ≤ Q) (hQ : ∀ j ρ, p j = out ρ → ∀ s ∈ Set.Icc 0 T, swift H γ ρ s ≤ Q) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ Λ : ℕ in atTop, ∀ᶠ c in atTop, ∀ t ∈ Set.Icc 0 T,
      ‖(moving hb q (q * Real.exp (-E)) ε p N Λ Q c).go t (beside φ (unit u c)) - beside (after ε (fun j => shown H γ q E (p j) t) φ) (Complex.exp (Complex.I * (c * E * t : ℝ)) • time (c * t) (unit u c))‖ ≤ η := by
  let κ := ∑ l, ‖φ l‖
  have κ0 : 0 ≤ κ := Finset.sum_nonneg fun l _ => norm_nonneg _
  let e := η / (κ + 1)
  have e0 : 0 < e := by positivity
  let S := ∑ l, ∑ j, ε l j
  have S0 : 0 ≤ S := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => ε0 l j
  have Sl : ∀ l, ∑ j, ε l j ≤ S := fun l => Finset.single_le_sum (f := fun l => ∑ j, ε l j) (fun l _ => Finset.sum_nonneg fun j _ => ε0 l j) (Finset.mem_univ l)
  let a := S * Q
  let D := 2 * a ^ 2 / q ^ 2 + (S * (q⁻¹ * Real.exp E)) ^ 2
  let η' := e ^ 2 / (4 * (S * |q⁻¹| + 1))
  have η1 : 0 < η' := by positivity
  filter_upwards [eventually_all.mpr fun j => miss_small g hb T0 η1 (p j) (good j) (hQ j)] with N h
  filter_upwards [eventually_all.mpr h] with Λ h
  have big : ∀ᶠ c : ℝ in atTop, 0 < c ∧ 2 * a ≤ q * c ∧ 4 * (D * T) ≤ e ^ 2 * c := by
    filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop q0).eventually_ge_atTop (2 * a), (tendsto_id.const_mul_atTop (by positivity : 0 < e ^ 2)).eventually_ge_atTop (4 * (D * T))] with c h1 h2 h3 using ⟨h1, h2, h3⟩
  filter_upwards [eventually_all.mpr h, unit_norm g.there, big] with c h one ⟨c0, small, large⟩ t ht
  set v := unit u c
  have paces : ∀ j, Continuous (pace H γ q E (p j)) := fun j => pace_flows g.smooth (p j) (good j)
  have cm : ∀ j, Continuous (miss hb u H γ N Λ Q c (p j)) := fun j => miss_flows hb g.smooth N Λ Q c (p j) (good j)
  have single : ∀ l, ‖((waves c).join (held hb q (q * Real.exp (-E)) (ε l) p N Λ Q c) (held_self hb q (q * Real.exp (-E)) (ε l) p N Λ Q c)).go t v - Complex.exp (-Complex.I * (∑ j, ε l j * shown H γ q E (p j) t : ℝ)) • Complex.exp (Complex.I * (c * E * t : ℝ)) • time (c * t) v‖ ≤ e := fun l => by
    let r : ℝ → ℝ := fun s => -(c * E) + ∑ j, ε l j * pace H γ q E (p j) s
    have cr : Continuous r := continuous_const.add (continuous_finset_sum _ fun j _ => continuous_const.mul (paces j))
    have hθ : ∀ s, HasDerivAt (fun s => -(c * E) * s + ∑ j, ε l j * shown H γ q E (p j) s) (r s) s := fun s =>
      (((hasDerivAt_id s).const_mul (-(c * E))).congr_deriv (mul_one _)).add (HasDerivAt.fun_sum fun j _ => (shown_rate g.smooth (good j) s).const_mul _)
    have ph := (waves c).join_phase (held hb q (q * Real.exp (-E)) (ε l) p N Λ Q c) (held_self hb q (q * Real.exp (-E)) (ε l) p N Λ Q c) cr hθ (by simp only [shown_start, mul_zero, Finset.sum_const_zero, add_zero]) v ht.1
    rw [one, mul_one] at ph
    have split : Complex.exp (-Complex.I * ((-(c * E) * t + ∑ j, ε l j * shown H γ q E (p j) t : ℝ) : ℂ)) • (waves c).go t v = Complex.exp (-Complex.I * (∑ j, ε l j * shown H γ q E (p j) t : ℝ)) • Complex.exp (Complex.I * (c * E * t : ℝ)) • time (c * t) v := by
      rw [smul_smul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [split] at ph
    have be0 : 0 ≤ beyond (ε l) p := Finset.sum_nonneg fun j _ => mul_nonneg (ε0 l j) (remote_nonneg _)
    have be1 : beyond (ε l) p ≤ S := le_trans (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (ε0 l j) (by cases p j <;> norm_num [remote])) (Sl l)
    have absS : (∑ j, |ε l j|) * Q ≤ a := mul_le_mul_of_nonneg_right (le_of_eq_of_le (Finset.sum_congr rfl fun j _ => abs_of_nonneg (ε0 l j)) (Sl l)) (by linarith)
    have D1 : (2 * a ^ 2 / q ^ 2 + (beyond (ε l) p * (q⁻¹ * Real.exp E)) ^ 2) / c ≤ D / c := by
      refine div_le_div_of_nonneg_right (add_le_add_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right be1 (by positivity)) 2) _) c0.le
    have i : ∫ s in (0 : ℝ)..t, ‖(waves c).seen (held hb q (q * Real.exp (-E)) (ε l) p N Λ Q c) s v - (r s : ℂ) • v‖ ≤ D / c * t + ∑ j, ε l j * (|q⁻¹| * η') := by
      have c1 : Continuous fun s => ‖(waves c).seen (held hb q (q * Real.exp (-E)) (ε l) p N Λ Q c) s v - (r s : ℂ) • v‖ := (((waves c).seen_flows _ continuous_const).sub ((Complex.continuous_ofReal.comp cr).smul continuous_const)).norm
      have c2 : Continuous fun s => D / c + ∑ j, ε l j * (|q⁻¹| * miss hb u H γ N Λ Q c (p j) s) := continuous_const.add (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_const.mul (cm j)))
      refine (intervalIntegral.integral_mono_on ht.1 (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _) fun s _ => (held_seen hb c0 (ε0 l) N Λ Q1 absS small one q0 s).trans (add_le_add_right D1 _)).trans ?_
      rw [intervalIntegral.integral_add intervalIntegrable_const ((continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_const.mul (cm j))).intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t, intervalIntegral.integral_finset_sum fun j _ => (continuous_const.mul (continuous_const.mul (cm j))).intervalIntegrable _ _]
      refine add_le_add_left (Finset.sum_le_sum fun j _ => ?_) _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans ?_ (h j)) (abs_nonneg _)) (ε0 l j)
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall fun s => miss_nonneg hb N Λ Q c (p j) s) ((cm j).intervalIntegrable _ _)
    refine (sq_le_sq₀ (norm_nonneg _) e0.le).mp (ph.trans ?_)
    have D0 : 0 ≤ D := by positivity
    have one' : D / c * t ≤ e ^ 2 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ c0]
      nlinarith [mul_le_mul_of_nonneg_left ht.2 D0]
    have two' : ∑ j, ε l j * (|q⁻¹| * η') ≤ e ^ 2 / 4 := by
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (Sl l) (by positivity)).trans ?_
      have x0 : 0 ≤ S * |q⁻¹| := by positivity
      rw [← mul_assoc]
      show S * |q⁻¹| * (e ^ 2 / (4 * (S * |q⁻¹| + 1))) ≤ _
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg e]
    linarith
  refine (world_norm _).trans ?_
  have parts : ∀ l, ‖((moving hb q (q * Real.exp (-E)) ε p N Λ Q c).go t (beside φ v) - beside (after ε (fun j => shown H γ q E (p j) t) φ) (Complex.exp (Complex.I * (c * E * t : ℝ)) • time (c * t) v)) l‖ ≤ ‖φ l‖ * e := fun l => by
    show ‖((waves c).join (held hb q (q * Real.exp (-E)) (ε l) p N Λ Q c) (held_self hb q (q * Real.exp (-E)) (ε l) p N Λ Q c)).go t (φ l • v) - (Complex.exp _ * φ l) • Complex.exp (Complex.I * (c * E * t : ℝ)) • time (c * t) v‖ ≤ _
    rw [map_smul, mul_comm (Complex.exp (-Complex.I * _)) (φ l), ← smul_smul (φ l), ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left (single l) (norm_nonneg _)
  refine (Finset.sum_le_sum fun l _ => parts l).trans ?_
  rw [← Finset.sum_mul]
  show κ * (η / (κ + 1)) ≤ η
  rw [show κ * (η / (κ + 1)) = η * (κ / (κ + 1)) by ring]
  exact mul_le_of_le_one_right η0.le ((div_le_one (by positivity)).mpr (by linarith))
end state

#print axioms log_below
#print axioms log_above
#print axioms log_apart
#print axioms taken_self
#print axioms taken_near
#print axioms seat_self
#print axioms seat_le
#print axioms remote_nonneg
#print axioms pace_pos
#print axioms pace_flows
#print axioms shown_rate
#print axioms shown_start
#print axioms near_self
#print axioms near_le
#print axioms held_self
#print axioms law_energy
#print axioms held_near
#print axioms miss_flows
#print axioms miss_nonneg
#print axioms miss_is
#print axioms miss_small
#print axioms held_seen
#print axioms moving_near
end Loaded
