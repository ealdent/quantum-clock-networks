import Ringed
import Restful

/- **Time from heavy clocks that rest between the waves.** Take any regular solution of Einstein's equations with waves around an axis, a mirror at a distance `R`, and heavy clocks at rest between them. The clocks bend the space, they slow the waves that pass them, and they change the rates of all clocks closer to the axis. The quantum theory lives on finitely many rings. If there are enough rings and the scale is large, there is a quantum state that follows the solution for as long as one likes, and the rates of the clocks are sharp in it. Then there is also a state of the whole in which nothing changes and in which the total energy has its given value. In this state the clocks show their proper times in the solution for one common moment, and no moment is special. -/
namespace Weighty
open Filter Topology Escort Rings Sturdy Refined Ringed Joined Restful Dials
open Untimed (ladder)
open Marked (spread)
open Answers
open Portrait (State)
open scoped ComplexConjugate InnerProductSpace

/-- **A regular solution with heavy clocks.** The matter has the density `e` and rests at distances of at least `ρ` from the axis. The wave has the height `ψ` and the speed `p`. The function `G` is the energy of the waves outside, and `L` is the speed of light. All of them are smooth up to a bound that may grow in time, and light has a positive speed at the mirror. -/
structure Weather (R ρ E : ℝ) (e : ℝ → ℝ) (ψ p G L : ℝ → ℝ → ℝ) : Prop where
  apart : 0 < ρ
  room : ρ ≤ R
  tame : ∀ Z, ∃ M, ∀ t, |t| ≤ Z → ∃ ψ' ψ'' p' a, Profile R E M e (ψ t) ψ' ψ'' (p t) p' (G t) (L t) a ∧ ∀ r ∈ Set.Icc 0 R, HasDerivAt (fun t => ψ t r) (L t r * p t r) t ∧ HasDerivAt (fun t => p t r) (a r) t
  flows : ∀ r ∈ Set.Icc 0 R, Continuous fun t => G t r
  light : ∀ t, 0 < L t R
  empty : ∀ r, r < ρ → e r = 0

/-- The rate of a clock at the distance `r`. -/
noncomputable def rate (ψ G : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ := Real.exp (-G t r - ψ t r)

section grid
variable {R : ℝ}

/-- The width of one of `n` rings. -/
noncomputable def width (R : ℝ) (n : ℕ) : ℝ := R / (n + 1 / 2)

theorem width_pos (R0 : 0 < R) (n : ℕ) : 0 < width R n := div_pos R0 (by positivity)

theorem width_all (R : ℝ) (n : ℕ) : (n + 1 / 2) * width R n = R := mul_div_cancel₀ _ (by positivity)

theorem width_small (R : ℝ) : Tendsto (width R) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- The rest mass on the ring `j`. -/
noncomputable def mass (R : ℝ) (e : ℝ → ℝ) (n j : ℕ) : ℝ := if j ≤ n then width R n * e (site (width R n) j) else 0

/-- The ring at the distance `σ`. -/
noncomputable def ring (R : ℝ) (n : ℕ) (σ : ℝ) : ℕ := min ⌊σ / width R n⌋₊ n

theorem ring_le (n : ℕ) (σ : ℝ) : ring R n σ ≤ n := min_le_right _ _

theorem ring_near (R0 : 0 < R) (n : ℕ) {σ : ℝ} (σ0 : 0 ≤ σ) (σ1 : σ ≤ R) : |site (width R n) (ring R n σ) - σ| ≤ width R n := by
  have d0 := width_pos R0 n
  have q0 : 0 ≤ σ / width R n := by positivity
  have a := Nat.floor_le q0
  have b := Nat.lt_floor_add_one (σ / width R n)
  have c : ⌊σ / width R n⌋₊ ≤ n := by
    refine Nat.lt_succ_iff.mp ((Nat.floor_lt q0).mpr ?_)
    rw [div_lt_iff₀ d0]
    have := width_all R n
    push_cast
    nlinarith
  rw [ring, min_eq_left c, site]
  rw [le_div_iff₀ d0] at a
  rw [div_lt_iff₀ d0] at b
  rw [abs_le]
  constructor <;> nlinarith
end grid

variable {R ρ E : ℝ} {e : ℝ → ℝ} {ψ p G L : ℝ → ℝ → ℝ} (w : Weather R ρ E e ψ p G L)
include w

theorem Weather.wide : 0 < R := w.apart.trans_le w.room

theorem Weather.heavy : ∀ r ∈ Set.Icc 0 R, 0 ≤ e r ∧ e r ≤ E := by
  obtain ⟨M, h⟩ := w.tame 0
  obtain ⟨_, _, _, _, P, _⟩ := h 0 (by simp)
  exact P.heavy

theorem Weather.full : 0 ≤ E := ((w.heavy 0 ⟨le_rfl, w.wide.le⟩).1).trans (w.heavy 0 ⟨le_rfl, w.wide.le⟩).2

/-- The clocks on the rings are as the estimates need them. -/
theorem laid {n : ℕ} (small : width R n ≤ ρ / 2) : Laid (2 * R) (ρ / 2) E (width R n) n (mass R e n) := by
  have d0 := width_pos w.wide n
  have all := width_all R n
  have inside : ∀ i, i ≤ n → site (width R n) i ∈ Set.Icc 0 R := fun i hi => site_in d0 all hi
  refine ⟨d0, by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) d0.le], by linarith [w.apart], w.full, fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · unfold mass
    split_ifs with h
    · exact mul_nonneg d0.le (w.heavy _ (inside i h)).1
    · exact le_rfl
  · unfold mass
    split_ifs with h
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (w.heavy _ (inside i h)).2 d0.le
    · exact mul_nonneg w.full d0.le
  · by_contra k
    refine hi ?_
    unfold mass
    split_ifs with h
    · rw [w.empty _ (by unfold site; linarith [w.apart]), mul_zero]
    · rfl

theorem rate_flows {r : ℝ} (hr : r ∈ Set.Icc 0 R) : Continuous (rate ψ G r) := by
  refine Real.continuous_exp.comp ((w.flows r hr).neg.sub (continuous_iff_continuousAt.mpr fun t => ?_))
  obtain ⟨M, h⟩ := w.tame |t|
  obtain ⟨_, _, _, _, _, d⟩ := h t le_rfl
  exact (d r hr).1.continuousAt

/-- **The solution on the rings.** Until the time `Z` all errors are at most `C` times the width of a ring. -/
theorem fits (Z : ℝ) : ∃ M C, 0 ≤ M ∧ 0 ≤ C ∧ ∀ n, width R n ≤ ρ / 2 → ∀ t, |t| ≤ Z →
    Even M (width R n) n (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) ∧
    L t (site (width R n) n) * p t (site (width R n) n) = 0 ∧
    (∀ j, j < n → |L t (site (width R n) j) * p t (site (width R n) j) - rise (width R n) n (mass R e n) (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) j| ≤ C * width R n) ∧
    (∀ j, j < n → |(L t (site (width R n) (j + 1)) * p t (site (width R n) (j + 1)) - rise (width R n) n (mass R e n) (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) (j + 1)) - (L t (site (width R n) j) * p t (site (width R n) j) - rise (width R n) n (mass R e n) (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) j)| ≤ C * width R n * width R n) ∧
    (∀ j, j < n → |wt (width R n) j * deriv (fun t => p t (site (width R n) j)) t - push (width R n) n (mass R e n) (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) j| ≤ C * width R n * width R n) ∧
    (∀ σ ∈ Set.Icc 0 R, |slow (width R n) n (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) (ring R n σ) - rate ψ G σ t| ≤ C * width R n) ∧
    |speed (width R n) n (mass R e n) (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) n - L t R| ≤ C * width R n := by
  have R0 := w.wide
  have E0 := w.full
  obtain ⟨M, h⟩ := w.tame Z
  by_cases Z0 : 0 ≤ Z
  swap
  · exact ⟨0, 0, le_rfl, le_rfl, fun n _ t ht => absurd ((abs_nonneg t).trans ht) Z0⟩
  have M0 : 0 ≤ M := by
    obtain ⟨_, _, _, _, P, _⟩ := h 0 (by simpa using Z0)
    exact (good P R0).1
  have a0 := cA_pos (M := M) R0
  have c0 := cC_pos R0 E0 M0
  have b0 := cB_pos R0 E0 M0
  have f0 : 0 ≤ cF R E M := by unfold cF cD; positivity
  let C₁ := Real.exp M * (R * cA R M)
  let C₂ := Real.exp M * (2 * M ^ 2 * R + M)
  let C₃ := E * Real.exp M
  have h1 : 0 ≤ C₁ := by positivity
  have h2 : 0 ≤ C₂ := by positivity
  have h3 : 0 ≤ C₃ := by positivity
  refine ⟨4 * M, cF R E M + (C₁ + C₂) + (cC R E M + C₃), by positivity, by positivity, fun n small t ht => ?_⟩
  obtain ⟨ψ', ψ'', p', a, P, d⟩ := h t ht
  set D := width R n
  have d0 : 0 < D := width_pos R0 n
  have all : (n + 1 / 2) * D = R := width_all R n
  have top : site D n = R := all
  set ψ₀ := ext fun i : Fin n => ψ t (site D i)
  set p₀ := ext fun i : Fin n => p t (site D i)
  have hψ : ∀ j, j ≤ n → ψ₀ j = ψ t (site D j) := fun j hj => by
    rcases hj.lt_or_eq with l | l
    · simp only [ψ₀, ext, dif_pos l]
    · subst l
      rw [top, P.mirror.1]
      exact ext_out _ le_rfl
  have hp : ∀ j, j ≤ n → p₀ j = p t (site D j) := fun j hj => by
    rcases hj.lt_or_eq with l | l
    · simp only [p₀, ext, dif_pos l]
    · subst l
      rw [top, P.mirror.2.1]
      exact ext_out _ le_rfl
  have hm : ∀ j, j ≤ n → mass R e n j = D * e (site D j) := fun j hj => if_pos hj
  obtain ⟨r1, r2, r3⟩ := refined P d0 all hψ hp hm
  have le : cF R E M * D ≤ (cF R E M + (C₁ + C₂) + (cC R E M + C₃)) * D := mul_le_mul_of_nonneg_right (by linarith) d0.le
  have le' := mul_le_mul_of_nonneg_right le d0.le
  refine ⟨even_fit P d0 all hψ hp, by rw [top, P.mirror.2.1, mul_zero], fun j hj => (r1 j hj).trans le, fun j hj => (r2 j hj).trans le', fun j hj => ?_, fun σ hσ => ?_, ?_⟩
  · rw [(d _ (site_in d0 all hj.le)).2.deriv]
    exact (r3 j hj).trans le'
  · have s1 := slow_fit P d0 all hψ hp (ring_le (R := R) n σ)
    have s2 := (pace P R0).2 _ (site_in d0 all (ring_le (R := R) n σ)) σ hσ
    have s3 := mul_le_mul_of_nonneg_left (ring_near R0 n hσ.1 hσ.2) h2
    have s4 := (abs_sub_le _ _ _).trans (add_le_add s1 (s2.trans s3))
    refine s4.trans ?_
    have := mul_nonneg f0 d0.le
    have := mul_nonneg (add_nonneg c0 h3) d0.le
    show C₁ * D + C₂ * D ≤ _
    linarith
  · have s1 := speed_fit P d0 all hψ hp hm (le_refl n)
    have e1 := edge_in d0 all (le_refl n)
    have s2 := change P.dL (load P R0).1 e1 (Set.right_mem_Icc.mpr R0.le)
    rw [show R - n * D = D / 2 by linarith, abs_of_pos (by positivity : 0 < D / 2)] at s2
    rw [abs_sub_comm] at s2 s1
    have s4 := (abs_sub_le _ _ _).trans (add_le_add s1 s2)
    refine s4.trans ?_
    have := mul_nonneg f0 d0.le
    have := mul_nonneg (add_nonneg h1 h2) d0.le
    have := mul_nonneg h3 d0.le
    show cC R E M * D + C₃ * (D / 2) ≤ _
    linarith


omit w in
/-- The operator for the rate of a clock at the distance `σ`, on `n` rings and at the scale `s`. -/
noncomputable def rateAt (R0 : 0 < R) (n : ℕ) (s σ : ℝ) : State (Fin n) →L[ℂ] State (Fin n) := rateOp (width_pos R0 n) n s (ring_le (R := R) n σ)

omit w in
/-- The operator for the speed of light at the mirror. -/
noncomputable def lightAt (R0 : 0 < R) (e : ℝ → ℝ) (n : ℕ) (s : ℝ) : State (Fin n) →L[ℂ] State (Fin n) := lightOp (width_pos R0 n) n (mass R e n) s

omit w in
/-- The motion of the waves with the heavy clocks. -/
noncomputable def swell (R0 : 0 < R) (e : ℝ → ℝ) (n : ℕ) (s : ℝ) : Motion (State (Fin n)) := sea (width_pos R0 n) n (mass R e n) s

omit w in
theorem enough {Λ A Z C D W δ t s ε : ℝ} {n : ℕ} (Λ0 : 0 ≤ Λ) (A0 : 0 ≤ A) (R0 : 0 < R) (D0 : 0 < D) (s0 : 0 < s) (nD : n * D ≤ R) (hδ : δ = 2 * ((C * D) ^ 2 * (n + (2 * R) ^ 2))) (t0 : 0 ≤ t) (tZ : t ≤ Z)
    (h1 : Λ * (Real.exp (A * Z) * (2 * (C ^ 2 * D * (R + 4 * R ^ 2 * D)) * Z)) + 2 * (C * D) ^ 2 ≤ ε / 2) (h2 : Λ * (Real.exp (A * Z) * (|W| / s ^ 2)) ≤ ε / 2) :
    Λ * (Real.exp (A * t) * (W / s ^ 2 + δ * t)) + 2 * (C * D) ^ 2 ≤ ε := by
  have x1 : Real.exp (A * t) ≤ Real.exp (A * Z) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left tZ A0)
  have x2 : W / s ^ 2 ≤ |W| / s ^ 2 := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
  have x3 : δ * t ≤ 2 * (C ^ 2 * D * (R + 4 * R ^ 2 * D)) * Z := by
    refine mul_le_mul ?_ tZ t0 (by positivity)
    have : C ^ 2 * D * (n * D) ≤ C ^ 2 * D * R := mul_le_mul_of_nonneg_left nD (by positivity)
    rw [hδ]
    nlinarith
  have x4 : 0 ≤ |W| / s ^ 2 := by positivity
  have x5 : 0 ≤ 2 * (C ^ 2 * D * (R + 4 * R ^ 2 * D)) * Z := mul_nonneg (by positivity) (t0.trans tZ)
  have x6 : Real.exp (A * t) * (W / s ^ 2 + δ * t) ≤ Real.exp (A * Z) * (|W| / s ^ 2 + 2 * (C ^ 2 * D * (R + 4 * R ^ 2 * D)) * Z) :=
    (mul_le_mul_of_nonneg_left (add_le_add x2 x3) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right x1 (add_nonneg x4 x5))
  have x7 := mul_le_mul_of_nonneg_left x6 Λ0
  rw [mul_add (Real.exp (A * Z)), mul_add Λ] at x7
  linarith

omit w in
theorem split {a b c k g C D Λ : ℝ} (h1 : (a - b) ^ 2 ≤ k ^ 2 * g) (h2 : |b - c| ≤ C * D) (g0 : 0 ≤ g) (hk : 2 * k ^ 2 ≤ Λ) : (a - c) ^ 2 ≤ Λ * g + 2 * (C * D) ^ 2 := by
  have h3 := sq_le_sq' (by linarith [(abs_le.mp h2).1]) (abs_le.mp h2).2
  have h4 := mul_le_mul_of_nonneg_right hk g0
  nlinarith [sq_nonneg ((a - b) - (b - c))]

omit w in
theorem gap_pos {d : ℝ} (d0 : 0 < d) {n : ℕ} (ξ η : Fin n → ℝ) : 0 ≤ gap (fun i : Fin n => wt d i) (form d n) ξ η := by
  rw [form_gap]
  exact Finset.sum_nonneg fun j _ => by have := (wt_pos d0 j).le; positivity

/-- For a given number of rings and a given scale: some quantum state follows the solution up to an explicit error. -/
theorem sails_at {Z M C : ℝ} (C0 : 0 ≤ C) {n : ℕ} (small : width R n ≤ ρ / 2) (fit : ∀ t, |t| ≤ Z →
    Even M (width R n) n (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) ∧
    L t (site (width R n) n) * p t (site (width R n) n) = 0 ∧
    (∀ j, j < n → |L t (site (width R n) j) * p t (site (width R n) j) - rise (width R n) n (mass R e n) (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) j| ≤ C * width R n) ∧
    (∀ j, j < n → |(L t (site (width R n) (j + 1)) * p t (site (width R n) (j + 1)) - rise (width R n) n (mass R e n) (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) (j + 1)) - (L t (site (width R n) j) * p t (site (width R n) j) - rise (width R n) n (mass R e n) (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) j)| ≤ C * width R n * width R n) ∧
    (∀ j, j < n → |wt (width R n) j * deriv (fun t => p t (site (width R n) j)) t - push (width R n) n (mass R e n) (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) j| ≤ C * width R n * width R n) ∧
    (∀ σ ∈ Set.Icc 0 R, |slow (width R n) n (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) (ring R n σ) - rate ψ G σ t| ≤ C * width R n) ∧
    |speed (width R n) n (mass R e n) (ext fun i : Fin n => ψ t (site (width R n) i)) (ext fun i : Fin n => p t (site (width R n) i)) n - L t R| ≤ C * width R n)
    {s : ℝ} (s0 : 0 < s) {A Λ : ℝ} (hA : A = 2 * apartC (2 * R) (ρ / 2) E M) (A0 : 0 ≤ A) (h1 : 2 * rateC (2 * R) (ρ / 2) M ^ 2 ≤ Λ) (h2 : 2 * lightC (2 * R) (ρ / 2) E M ^ 2 ≤ Λ) :
    ∃ x : State (Fin n), ‖x‖ = 1 ∧ ∀ t ∈ Set.Icc 0 Z, (∀ σ ∈ Set.Icc ρ R, ‖rateAt w.wide n s σ ((swell w.wide e n s).go t x) - (rate ψ G σ t : ℂ) • (swell w.wide e n s).go t x‖ ^ 2 ≤ Λ * (Real.exp (A * t) * ((∑ k, (tuned (width_pos w.wide n) n).ω k) * spread (Fin n) / s ^ 2 + 2 * ((C * width R n) ^ 2 * (n + (2 * R) ^ 2)) * t)) + 2 * (C * width R n) ^ 2) ∧
      ‖lightAt w.wide e n s ((swell w.wide e n s).go t x) - (L t R : ℂ) • (swell w.wide e n s).go t x‖ ^ 2 ≤ Λ * (Real.exp (A * t) * ((∑ k, (tuned (width_pos w.wide n) n).ω k) * spread (Fin n) / s ^ 2 + 2 * ((C * width R n) ^ 2 * (n + (2 * R) ^ 2)) * t)) + 2 * (C * width R n) ^ 2 := by
  have R0 := w.wide
  have ρ0 := w.apart
  have d0 : 0 < width R n := width_pos R0 n
  have all : (n + 1 / 2) * width R n = R := width_all R n
  have Λ0 : 0 ≤ Λ := le_trans (by positivity) h1
  have la := laid w small
  have inside : ∀ i : Fin n, site (width R n) i ∈ Set.Icc 0 R := fun i => site_in d0 all i.2.le
  have dψ : ∀ (i : Fin n) t, HasDerivAt (fun t => ψ t (site (width R n) i)) (L t (site (width R n) i) * p t (site (width R n) i)) t := fun i t => by
    obtain ⟨_, h⟩ := w.tame |t|
    obtain ⟨_, _, _, _, _, d⟩ := h t le_rfl
    exact (d _ (inside i)).1
  have dp : ∀ (i : Fin n) t, HasDerivAt (fun t => p t (site (width R n) i)) (deriv (fun t => p t (site (width R n) i)) t) t := fun i t => by
    obtain ⟨_, h⟩ := w.tame |t|
    obtain ⟨_, _, _, _, _, d⟩ := h t le_rfl
    exact (d _ (inside i)).2.differentiableAt.hasDerivAt
  obtain ⟨x, x1, hx⟩ := escorted (tuned d0 n) (fun i => wt_pos d0 i) (rings_force (n := n) d0 (mass R e n)) (ψ₀ := fun t i => ψ t (site (width R n) i)) (p₀ := fun t i => p t (site (width R n) i)) (ψ₁ := fun t i => L t (site (width R n) i) * p t (site (width R n) i)) (p₁ := fun t i => deriv (fun t => p t (site (width R n) i)) t)
    dψ dp (C := A) (δ := 2 * ((C * width R n) ^ 2 * (n + (2 * R) ^ 2))) (Z := Z) A0 (by positivity) (fun t t0 tZ ψ' p' => by
      obtain ⟨ev, vn, r1, r2, r3, _⟩ := fit t (by rwa [abs_of_nonneg t0])
      rw [hA]
      exact steady la ev (v₀ := fun j => L t (site (width R n) j) * p t (site (width R n) j)) (u₀ := fun j => deriv (fun t => p t (site (width R n) j)) t) vn (by positivity) r1 r2 r3 ψ' p') s0
  refine ⟨x, x1, fun t ht => ?_⟩
  obtain ⟨ev, _, _, _, _, near₁, near₂⟩ := fit t (by rw [abs_of_nonneg ht.1]; exact ht.2)
  refine ⟨fun σ hσ => ?_, ?_⟩
  · have σi : σ ∈ Set.Icc 0 R := ⟨ρ0.le.trans hσ.1, hσ.2⟩
    have far : ρ / 2 ≤ ((ring R n σ : ℕ) + 1 / 2 : ℝ) * width R n := by
      have := (abs_le.mp (ring_near R0 n σi.1 σi.2)).1
      have h : site (width R n) (ring R n σ) = ((ring R n σ : ℕ) + 1 / 2 : ℝ) * width R n := rfl
      rw [← h]
      linarith [hσ.1]
    exact hx t ht.1 ht.2 _ (slow_calm (n := n) d0 (ring_le (R := R) n σ)) (rate ψ G σ t) Λ (2 * (C * width R n) ^ 2) Λ0 fun ψ' p' => split ((close la ev ψ' p').1 _ (ring_le n σ) far) (near₁ σ σi) (gap_pos d0 _ _) h1
  · exact hx t ht.1 ht.2 _ (light_calm d0 n (mass R e n)) (L t R) Λ (2 * (C * width R n) ^ 2) Λ0 fun ψ' p' => split (close la ev ψ' p').2 near₂ (gap_pos d0 _ _) h2

/-- **A quantum state follows the solution.** For any time `Z` and any error there are enough rings and a scale such that some quantum state follows the solution until the time `Z`: the rates of the clocks at all distances from `ρ` to the mirror, and the speed of light at the mirror, are sharp in it and have the values from the solution. -/
theorem sails {Z e₀ : ℝ} (e0 : 0 < e₀) : ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∃ x : State (Fin n), ‖x‖ = 1 ∧ ∀ t ∈ Set.Icc 0 Z,
    (∀ σ ∈ Set.Icc ρ R, ‖rateAt w.wide n s σ ((swell w.wide e n s).go t x) - (rate ψ G σ t : ℂ) • (swell w.wide e n s).go t x‖ ≤ e₀) ∧
      ‖lightAt w.wide e n s ((swell w.wide e n s).go t x) - (L t R : ℂ) • (swell w.wide e n s).go t x‖ ≤ e₀ := by
  have R0 := w.wide
  have E0 := w.full
  have ρ0 := w.apart
  obtain ⟨M, C, M0, C0, fit⟩ := fits w Z
  have r0 : 0 ≤ rateC (2 * R) (ρ / 2) M := by unfold rateC; positivity
  have l0 : 0 ≤ lightC (2 * R) (ρ / 2) E M := by unfold lightC; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * apartC (2 * R) (ρ / 2) E M := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; unfold apartC; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2 * (rateC (2 * R) (ρ / 2) M ^ 2 + lightC (2 * R) (ρ / 2) E M ^ 2) := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have h1 : 2 * rateC (2 * R) (ρ / 2) M ^ 2 ≤ Λ := by have := sq_nonneg (lightC (2 * R) (ρ / 2) E M); linarith
  have h2 : 2 * lightC (2 * R) (ρ / 2) E M ^ 2 ≤ Λ := by have := sq_nonneg (rateC (2 * R) (ρ / 2) M); linarith
  have cb : Tendsto (fun n => Λ * (Real.exp (A * Z) * (2 * (C ^ 2 * width R n * (R + 4 * R ^ 2 * width R n)) * Z)) + 2 * (C * width R n) ^ 2) atTop (𝓝 0) := by
    have c : Continuous fun D : ℝ => Λ * (Real.exp (A * Z) * (2 * (C ^ 2 * D * (R + 4 * R ^ 2 * D)) * Z)) + 2 * (C * D) ^ 2 := by fun_prop
    have := (c.tendsto 0).comp (width_small R)
    simpa using this
  filter_upwards [cb.eventually_le_const (by positivity : 0 < e₀ ^ 2 / 2), (width_small R).eventually_le_const (by positivity : 0 < ρ / 2)] with n hb small
  have cs : Tendsto (fun s : ℝ => Λ * (Real.exp (A * Z) * (|(∑ k, (tuned (width_pos R0 n) n).ω k) * spread (Fin n)| / s ^ 2))) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := |(∑ k, (tuned (width_pos R0 n) n).ω k) * spread (Fin n)|)).div_atTop (tendsto_pow_atTop (two_ne_zero) (α := ℝ))).const_mul (Real.exp (A * Z))).const_mul Λ
    simpa using this
  filter_upwards [cs.eventually_le_const (by positivity : 0 < e₀ ^ 2 / 2), eventually_gt_atTop 0] with s hs s0
  obtain ⟨x, x1, hx⟩ := sails_at w C0 small (fit n small) s0 hA A0 h1 h2
  have d0 := width_pos R0 n
  have nD : n * width R n ≤ R := by linarith [width_all R n]
  refine ⟨x, x1, fun t ht => ?_⟩
  have main := enough Λ0 A0 R0 d0 s0 nD rfl ht.1 ht.2 hb hs
  exact ⟨fun σ hσ => (sq_le_sq₀ (norm_nonneg _) e0.le).mp (((hx t ht).1 σ hσ).trans main), (sq_le_sq₀ (norm_nonneg _) e0.le).mp ((hx t ht).2.trans main)⟩

/-- The speed of light at the mirror does not change in the solution. -/
theorem light_stays {t : ℝ} (t0 : 0 ≤ t) : L t R = L 0 R := by
  refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε ε0 => ?_)
  obtain ⟨n, h⟩ := (sails w (Z := t) (half_pos ε0)).exists
  obtain ⟨s, x, x1, h⟩ := h.exists
  have a := (h t ⟨t0, le_rfl⟩).2
  have b := (h 0 ⟨le_rfl, t0⟩).2
  have y1 : ‖(swell w.wide e n s).go t x‖ = 1 := (((swell w.wide e n s).go t).norm_map x).trans x1
  rw [(swell w.wide e n s).zero, ← ((swell w.wide e n s).go t).norm_map, map_sub, map_smul] at b
  rw [show lightAt w.wide e n s ((swell w.wide e n s).go t x) = (swell w.wide e n s).go t (lightAt w.wide e n s x) from light_along _ _ _ _ _ _] at a
  set y := (swell w.wide e n s).go t x
  set z := (swell w.wide e n s).go t (lightAt w.wide e n s x)
  have k : ((L t R - L 0 R : ℝ) : ℂ) • y = (z - (L 0 R : ℂ) • y) - (z - (L t R : ℂ) • y) := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  have q := congrArg norm k
  rw [norm_smul, y1, mul_one, Complex.norm_real, Real.norm_eq_abs] at q
  rw [zero_add, q]
  exact (norm_sub_le _ _).trans (by linarith)

section law
variable {m : ℕ}

omit w in
theorem rate_at_self (R0 : 0 < R) (n : ℕ) (s σ : ℝ) : IsSelfAdjoint (rateAt R0 n s σ) := rate_self _ _ _ _

omit w in
theorem light_at_self (R0 : 0 < R) (e : ℝ → ℝ) (n : ℕ) (s : ℝ) : IsSelfAdjoint (lightAt R0 e n s) := light_self _ _ _ _

/-- The bounds for the rates and the speed of light do not depend on the number of rings or on the scale. -/
theorem bounded {n : ℕ} (small : width R n ≤ ρ / 2) (s : ℝ) : (∀ x ∈ Set.Icc ρ R, ‖rateAt w.wide n s x‖ ≤ 1 + (2 * R * E + 1) * Real.exp (2 * R / (ρ / 2))) ∧ ‖lightAt w.wide e n s‖ ≤ 1 + (2 * R * E + 1) * Real.exp (2 * R / (ρ / 2)) := by
  have R0 := w.wide
  have E0 := w.full
  have la := laid w small
  have ex := (Real.exp_pos (2 * R / (ρ / 2))).le
  refine ⟨fun x hx => ?_, (light_le la).trans (by linarith)⟩
  have far : ρ / 2 ≤ ((ring R n x : ℕ) + 1 / 2 : ℝ) * width R n := by
    have := (abs_le.mp (ring_near R0 n (w.apart.le.trans hx.1) hx.2)).1
    have h : site (width R n) (ring R n x) = ((ring R n x : ℕ) + 1 / 2 : ℝ) * width R n := rfl
    rw [← h]
    linarith [hx.1]
  refine (rate_le la (ring_le (R := R) n x) far).trans ?_
  have : 0 ≤ 2 * R * E * Real.exp (2 * R / (ρ / 2)) := by positivity
  linarith

/-- The speed of light at the mirror stays sharp with the value from the start. -/
theorem stays_sharp {n : ℕ} {s Z e₀ : ℝ} {x : State (Fin n)} (hx : ∀ t ∈ Set.Icc 0 Z, (∀ σ ∈ Set.Icc ρ R, ‖rateAt w.wide n s σ ((swell w.wide e n s).go t x) - (rate ψ G σ t : ℂ) • (swell w.wide e n s).go t x‖ ≤ e₀) ∧
      ‖lightAt w.wide e n s ((swell w.wide e n s).go t x) - (L t R : ℂ) • (swell w.wide e n s).go t x‖ ≤ e₀) : ∀ t ∈ Set.Icc 0 Z, ‖lightAt w.wide e n s ((swell w.wide e n s).go t x) - (L 0 R : ℂ) • (swell w.wide e n s).go t x‖ ≤ e₀ := fun t ht => by
  have h := (hx t ht).2
  rwa [light_stays w ht.1] at h

/-- **Time from heavy clocks that rest between the waves.** Let a regular solution of Einstein's equations be given with waves and with heavy clocks at distances of at least `ρ` from the axis, inside a mirror at the distance `R`. Take dials on clocks at any distances `σ j` in this range. The speed of light `u` for the whole is less than what the waves and the rest masses leave. For any small errors there are a period `P`, dials with enough marks, enough rings and a scale such that the following holds. There is a number `ν > 0`, nearly the one from the solution, and a state `Φ` of the whole on which the total energy is zero up to `κ`, so that nothing changes. In this state the clocks show their proper times in the solution for one common moment, no moment is special, and the rates at further places are those at this moment. -/
theorem weighty {σ : Fin m → ℝ} (hσ : ∀ j, σ j ∈ Set.Icc ρ R) (j₀ : Fin m) {I : Type*} [Fintype I] {σ' : I → ℝ} (hσ' : ∀ i, σ' i ∈ Set.Icc ρ R) {u : ℝ} (room : u < L 0 R) {κ η δ τ : ℝ} (κ0 : 0 < κ) (η0 : 0 < η) (δ0 : 0 < δ) (τ0 : 0 ≤ τ) :
    ∃ P, 0 < P ∧ ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∃ ν, 0 < ν ∧ |ν - (L 0 R - u)| ≤ η ∧ ∃ Φ : Whole (State (Fin n)) m K, ‖Φ‖ = 1 ∧
      ∑ l, ‖account (lightAt w.wide e n s) (fun j => rateAt w.wide n s (σ j)) (s ^ 2) (u + ν) (ladder K P l) (Φ l)‖ ^ 2 ≤ κ ^ 2 ∧
      (∀ t, ‖(lawful (light_at_self w.wide e n s) (fun j => rate_at_self w.wide n s (σ j)) (s ^ 2) (u + ν) K P).go t Φ - Φ‖ ≤ κ * |t|) ∧
      ∃ moment : (Fin m → Fin K) → ℝ, (∀ d, 0 ≤ moment d) ∧
        1 - η ≤ chance {d | d ∈ Untimed.near K P (fun j => ∫ t in (0 : ℝ)..moment d, rate ψ G (σ j) t) δ} Φ ∧ (∀ t, chance {d | |moment d - t| ≤ τ} Φ ≤ η) ∧
        ∀ i, ∑ d, ‖rateAt w.wide n s (σ' i) (dial Φ d) - (rate ψ G (σ' i) (moment d) : ℂ) • dial Φ d‖ ^ 2 ≤ η := by
  have E0 := w.full
  have R0 := w.wide
  have ρ0 := w.apart
  have sub : ∀ {x}, x ∈ Set.Icc ρ R → x ∈ Set.Icc 0 R := fun h => ⟨ρ0.le.trans h.1, h.2⟩
  obtain ⟨P, P0, Z, Z0, all⟩ := founded (r := fun j => rate ψ G (σ j)) (fun j => rate_flows w (sub (hσ j))) (fun j t => Real.exp_pos _) j₀ (f := fun i => rate ψ G (σ' i)) (fun i => rate_flows w (sub (hσ' i))) (fun i t => (Real.exp_pos _).le) (w.light 0).le room (by positivity : 0 ≤ 1 + (2 * R * E + 1) * Real.exp (2 * R / (ρ / 2))) κ0 η0 δ0 τ0
  refine ⟨P, P0, ?_⟩
  filter_upwards [all] with K ⟨e₀, e0, c₁, all⟩
  filter_upwards [sails w (Z := Z) e0, (width_small R).eventually_le_const (by positivity : 0 < ρ / 2)] with n sail small
  filter_upwards [sail, (tendsto_pow_atTop (two_ne_zero) (α := ℝ)).eventually_ge_atTop c₁] with s ⟨x, x1, hx⟩ hs
  obtain ⟨rC, lC⟩ := bounded w small s
  exact all (State (Fin n)) (swell w.wide e n s) x x1 (lightAt w.wide e n s) (light_at_self w.wide e n s) (s ^ 2) hs (sea_moves (width_pos w.wide n) n (mass R e n) s) (fun j => rateAt w.wide n s (σ j)) (fun j => rate_at_self w.wide n s (σ j)) (fun i => rateAt w.wide n s (σ' i))
    lC (fun j => rC _ (hσ j)) (fun i => rC _ (hσ' i)) (stays_sharp w hx) (fun t ht j => (hx t ht).1 _ (hσ j)) (fun t ht i => (hx t ht).1 _ (hσ' i))
end law

#print axioms width_pos
#print axioms width_all
#print axioms width_small
#print axioms ring_le
#print axioms ring_near
#print axioms Weather.wide
#print axioms Weather.heavy
#print axioms Weather.full
#print axioms laid
#print axioms rate_flows
#print axioms fits
#print axioms enough
#print axioms split
#print axioms gap_pos
#print axioms sails_at
#print axioms sails
#print axioms light_stays
#print axioms rate_at_self
#print axioms light_at_self
#print axioms bounded
#print axioms stays_sharp
#print axioms weighty
end Weighty
