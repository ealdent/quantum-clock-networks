import Onehistory
import Onewave

/- **Time from exclusive answers, in one state that never changes.** Matter and one wave of true light are in one state with one exact energy. The wave is the clock. It is asked with exclusive answers: one of the `2 J` marks of `Wavedial`, or "another number of quanta". `Tells` says what the answers show: there is hardly any chance for no mark, all marks have the same chance, and the states of the matter at the marks are the moments of **one** solution of Schrödinger's equation in a classical wave, at each mark and not only on the average. The error `δ` is at most a constant times `1 / N + 1 / J ^ 2` for each round of the wave, with `N` quanta. This holds for every solution of the equation without time (`every_solution`). If no state of the matter is left alone both by its energy and by its coupling to the wave, the matter at some mark is in another state than at the first one (`every_change`). There are such solutions (`clock`, `exact_clock`, `atom_clock`). The marks tell the time within one round of the wave: after `2 J` marks they begin again, so the solution of Schrödinger's equation repeats itself after each round up to its phase and the errors. The block of numbers of quanta is chosen around `E / f`, so the question is made for the energy of the state. `Tells` alone also holds for matter that does not move, which is why `every_change` is needed. -/
namespace Exactmarks
open ContinuousLinearMap Nearnumber Wavedial Wavecourse Mustturn Onehistory
open OneTime (turn turn_norm)
open Bodycourse Drifting Onedipole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The marks of the wave tell the time of the matter.** The state `φ` has the energy `E`, so the wave has about `E / f` quanta. `l` is the strength of a single quantum, and the field of the wave has the strength `2 l √(E / f)`.
* `fits`: the dial has room on the numbers of quanta, so its `2 J` marks are exclusive answers (`Wavedial.exclusive`).
* `others`: the chance to find no mark is at most `δ`.
* `even`: every mark has the chance `1 / (2 J)`, up to the share `δ`.
* `one`: there is one solution `ψ` of Schrödinger's equation in the classical wave. The matter that is left at the mark `b`, times `√(2 J)` and up to the turning of its phase, is `ψ` at the time `b π / (J f)`. The error is at most `δ` for each round. -/
structure Tells (f : ℝ) (h d : W →L[ℂ] W) (l E : ℝ) (φ : ℕ → W) (J : ℕ) (δ : ℝ) : Prop where
  fits : J ≤ ⌊E / f⌋₊
  others : 1 - δ ≤ ∑ n ∈ block (E / f) J, ‖φ n‖ ^ 2
  even : ∀ b < 2 * J, |2 * J * ‖left (E / f) J φ b‖ ^ 2 - 1| ≤ δ
  one : ∃ ψ : ℝ → W, Solves h d f (l * √(E / f)) ψ ∧ ∀ b : ℕ, ‖turn (-E * (b * (Real.pi / (J * f)))) • (√(2 * J) : ℂ) • left (E / f) J φ b - ψ (b * (Real.pi / (J * f)))‖ ≤ δ * (b / (2 * J))

/-- **The matter changes from mark to mark.** At some mark its state, times `√(2 J)` and without its phase, differs by more than `y` from the state at the first mark. With `Tells` the lengths of these states differ from one by at most `δ`, so for `δ` well below `y` the states themselves differ and not only their lengths. -/
def Differs (N : ℝ) (J : ℕ) (φ : ℕ → W) (y : ℝ) : Prop := ∃ b < 2 * J, y < 2 * J * ‖own (left N J φ b) - own (left N J φ 0)‖

theorem scaled {J : ℕ} (J0 : J ≠ 0) (N : ℝ) (φ : ℕ → W) (b : ℕ) : (√(2 * J) : ℂ) • left N J φ b = view N J φ (b * (Real.pi / J)) := by
  have j : (0 : ℝ) < √(2 * J) := Real.sqrt_pos.mpr (by positivity)
  rw [left_view, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ j.ne', Complex.ofReal_one, one_smul]

theorem own_scaled {J : ℕ} (J0 : J ≠ 0) (N : ℝ) (φ : ℕ → W) (b c : ℕ) : 2 * J * ‖own (left N J φ b) - own (left N J φ c)‖ = ‖own (view N J φ (b * (Real.pi / J))) - own (view N J φ (c * (Real.pi / J)))‖ := by
  have j : (0 : ℝ) < 2 * J := by positivity
  have e : ∀ b : ℕ, own (view N J φ (b * (Real.pi / J))) = ((2 * J : ℝ) : ℂ) • own (left N J φ b) := fun b => by
    rw [← scaled J0, own, own, step_smul_left, step_smul_right, smul_smul, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt j.le]
  rw [e, e, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg j.le]

variable [CompleteSpace W]

/-- What is used of a solution, with one constant `K` for the rest, `V` for the length and `Q` for all errors. -/
structure Good (f D G V K Q : ℝ) : Prop where
  V0 : 0 ≤ V
  K0 : 0 ≤ K
  Q0 : 0 ≤ Q
  all : ∀ (h d : W →L[ℂ] W) (l E : ℝ) (φ : ℕ → W) (J : ℕ), adjoint h = h → adjoint d = d → ‖h‖ ≤ D → ‖(l : ℂ) • d‖ * √(E / f + 1) ≤ G → Still f h ((l : ℂ) • d) E φ → 2 ≤ J → (J : ℝ) ≤ E / f →
    (∀ θ, ‖view (E / f) J φ θ‖ ≤ V) ∧ Tells f h d l E φ J (Q * (1 / (E / f) + 1 / (J : ℝ) ^ 2)) ∧
    ∃ ψ : ℝ → W, ψ 0 = view (E / f) J φ 0 ∧ (∀ t, ‖ψ t‖ = ‖ψ 0‖) ∧ Solves h d f (l * √(E / f)) ψ ∧ ∀ t, 0 ≤ t → ‖turn (-E * t) • view (E / f) J φ (f * t) - ψ t‖ ≤ K * (1 / (E / f) + 1 / (J : ℝ) ^ 2) * t

theorem good {f D G : ℝ} (f0 : 0 < f) (D0 : 0 ≤ D) (G0 : 0 ≤ G) : ∃ V K Q : ℝ, Good (W := W) f D G V K Q := by
  obtain ⟨C, C0, near⟩ := near_number (W := W) f0 D0 G0 6
  obtain ⟨S, S0, add⟩ := squares_add
  set K := G * C * (2 * S + 32) with hK
  have K0 : 0 ≤ K := by positivity
  set P := 2 * Real.pi / f with hP
  have P0 : 0 < P := by positivity
  refine ⟨C * S, K, K * P + 4 * (C * S) * (K * P) + 4 * C ^ 2 * S, by positivity, K0, by positivity, fun h d l E φ J self sym hD hG s J2 le => ?_⟩
  have j : (0 : ℝ) < J := by positivity
  have N0 : 0 < E / f := j.trans_le le
  have E0 : 0 ≤ E := by
    have := mul_pos N0 f0
    rw [div_mul_cancel₀ _ f0.ne'] at this
    exact this.le
  have nr : Near (E / f) C φ := near h _ E φ E0 s hD hG
  have v := view_size nr C0 (add (E / f) (block (E / f) J))
  have small := rest_small nr N0 C0 hG J2 le (add _ _) S0
  rw [← hK] at small
  obtain ⟨ψ, start, len, sol, close⟩ := history self sym s small
  set ε := 1 / (E / f) + 1 / (J : ℝ) ^ 2 with hε
  have e1 : 1 / (J : ℝ) ^ 2 ≤ ε := le_add_of_nonneg_left (by positivity)
  have ε0 : 0 ≤ ε := by positivity
  have J0 : J ≠ 0 := by omega
  have q : 4 * C ^ 2 * S * (1 / (J : ℝ) ^ 2) ≤ 4 * C ^ 2 * S * ε := mul_le_mul_of_nonneg_left e1 (by positivity)
  have most := nearly_all s nr N0.le J2 le (add (E / f))
  have moment : ∀ b : ℕ, f * (b * (Real.pi / (J * f))) = b * (Real.pi / J) := fun b => by field_simp
  have time : ∀ b : ℕ, (b : ℝ) * (Real.pi / (J * f)) = P * (b / (2 * J)) := fun b => by rw [hP]; field_simp
  have at_mark : ∀ b : ℕ, ‖turn (-E * (b * (Real.pi / (J * f)))) • view (E / f) J φ (b * (Real.pi / J)) - ψ (b * (Real.pi / (J * f)))‖ ≤ K * P * ε * (b / (2 * J)) := fun b => by
    have k := close (b * (Real.pi / (J * f))) (by positivity)
    rw [moment] at k
    refine k.trans (le_of_eq ?_)
    rw [time]
    ring
  have x1 : 0 ≤ K * P * ε := by positivity
  have x2 : 0 ≤ 4 * (C * S) * (K * P) * ε := by positivity
  have x3 : 0 ≤ 4 * C ^ 2 * S * ε := by positivity
  refine ⟨v, ⟨Nat.le_floor le, ?_, fun b hb => ?_, ψ, sol, fun b => ?_⟩, ψ, start, len, sol, close⟩
  · linarith
  · have lens : ∀ b : ℕ, b < 2 * J → |‖view (E / f) J φ (b * (Real.pi / J))‖ - ‖view (E / f) J φ 0‖| ≤ K * P * ε := fun b hb => by
      have k := (abs_norm_sub_norm_le _ _).trans (at_mark b)
      rw [norm_smul, turn_norm, one_mul, len, start] at k
      refine k.trans (mul_le_of_le_one_right x1 ((div_le_one (by positivity)).mpr ?_))
      exact_mod_cast hb.le
    have all : ∑ n ∈ block (E / f) J, ‖φ n‖ ^ 2 ≤ 1 := sum_le_hasSum _ (fun _ _ => sq_nonneg _) s.one
    refine (chances J0 v lens most all hb).trans ?_
    linarith
  · rw [scaled J0]
    refine (at_mark b).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith

/-- **Every solution without time tells the time by its marks.** The matter has any energy `h` that is bounded by `D`, and couples by any quantity `d` to one wave of true light with the frequency `f`. `G` bounds the strength of the wave. Then there is a constant `Q` for all solutions of the equation without time: with `N = E / f` quanta and `2 J` marks the error is at most `Q * (1 / N + 1 / J ^ 2)`. -/
theorem every_solution {f D G : ℝ} (f0 : 0 < f) (D0 : 0 ≤ D) (G0 : 0 ≤ G) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (h d : W →L[ℂ] W) (l E : ℝ) (φ : ℕ → W) (J : ℕ), adjoint h = h → adjoint d = d → ‖h‖ ≤ D → ‖(l : ℂ) • d‖ * √(E / f + 1) ≤ G → Still f h ((l : ℂ) • d) E φ → 2 ≤ J → (J : ℝ) ≤ E / f → Tells f h d l E φ J (Q * (1 / (E / f) + 1 / (J : ℝ) ^ 2)) := by
  obtain ⟨V, K, Q, g⟩ := good (W := W) f0 D0 G0
  exact ⟨Q, g.Q0, fun h d l E φ J self sym hD hG s J2 le => (g.all h d l E φ J self sym hD hG s J2 le).2.1⟩

/-- **In every such solution the matter changes from mark to mark.** The matter has finitely many levels, and no state is left alone both by `h` and by `d`. The strength of the wave lies between two fixed bounds. Then the change `y` and the needed number `J₀` of marks do not depend on the solution. -/
theorem every_change [FiniteDimensional ℂ W] {f G σ₀ : ℝ} (f0 : 0 < f) (G0 : 0 ≤ G) (σ0 : 0 < σ₀) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) :
    ∃ (y : ℝ) (J₀ : ℕ), 0 < y ∧ 2 ≤ J₀ ∧ ∀ (l E : ℝ) (φ : ℕ → W) (J : ℕ), ‖(l : ℂ) • d‖ * √(E / f + 1) ≤ G → σ₀ ≤ l * √(E / f) → Still f h ((l : ℂ) • d) E φ → J₀ ≤ J → (J : ℝ) ≤ E / f → Differs (E / f) J φ y := by
  obtain ⟨V, K, Q, g⟩ := good (W := W) f0 (norm_nonneg h) G0
  obtain ⟨c, c0, turns⟩ := must_turn self sym apart f0 σ0 G0
  have V0 := g.V0
  have K0 := g.K0
  have Q0 := g.Q0
  set P := 2 * Real.pi / f with hP
  have P0 : 0 < P := by positivity
  set L := 2 * (‖h‖ + 2 * G) * V ^ 2 with hL
  have L0 : 0 ≤ L := by positivity
  set X := 2 * (c * Q) + 2 * (2 * V * (K * P)) + L * (Real.pi / f) with hX
  have X0 : 0 ≤ X := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * X / c)
  refine ⟨c / 4, m + 2, by positivity, by omega, fun l E φ J hG hσ s mJ le => ?_⟩
  have J2 : 2 ≤ J := by omega
  have J0 : J ≠ 0 := by omega
  have j : (0 : ℝ) < J := by positivity
  have j1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  have N0 : 0 < E / f := j.trans_le le
  have few : X * (1 / J) < c / 4 := by
    have : (m : ℝ) ≤ J := by exact_mod_cast (by omega : m ≤ J)
    have k := hm.trans_le this
    rw [div_lt_iff₀ c0] at k
    rw [mul_one_div, div_lt_iff₀ j]
    linarith
  obtain ⟨v, tells, ψ, start, len, sol, close⟩ := g.all h d l E φ J self sym le_rfl hG s J2 le
  set ε := 1 / (E / f) + 1 / (J : ℝ) ^ 2 with hε
  have ε0 : 0 ≤ ε := by positivity
  have εJ : ε ≤ 2 * (1 / J) := by
    have a : 1 / (E / f) ≤ 1 / J := one_div_le_one_div_of_le j le
    have b : 1 / (J : ℝ) ^ 2 ≤ 1 / J := one_div_le_one_div_of_le j (by nlinarith)
    linarith
  have hG' : |l * √(E / f)| * ‖d‖ ≤ G := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : E / f ≤ E / f + 1)) (norm_nonneg ((l : ℂ) • d))).trans hG)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), norm_smul, Complex.norm_real, Real.norm_eq_abs]
    ring
  have vψ : ∀ t, ‖ψ t‖ ≤ V := fun t => by rw [len, start]; exact v 0
  by_contra no
  have no' : ∀ b < 2 * J, ‖own (view (E / f) J φ (b * (Real.pi / J))) - own (view (E / f) J φ 0)‖ ≤ c / 4 := fun b hb => by
    have k := own_scaled J0 (E / f) φ b 0
    rw [Nat.cast_zero, zero_mul] at k
    rw [← k]
    exact not_lt.mp fun lt => no ⟨b, hb, lt⟩
  have marks : ∀ b ≤ 2 * J, ‖own (view (E / f) J φ (b * (Real.pi / J))) - own (view (E / f) J φ 0)‖ ≤ c / 4 := fun b hb => by
    rcases hb.lt_or_eq with lt | rfl
    · exact no' b lt
    · have e : view (E / f) J φ ((2 * J : ℕ) * (Real.pi / J)) = view (E / f) J φ 0 := by
        unfold view
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_zero, turn_zero, ← turn_round n]
        congr 2
        push_cast
        field_simp
      rw [e, sub_self, norm_zero]
      positivity
  have lip : ∀ u t, ‖own (ψ t) - own (ψ u)‖ ≤ L * |t - u| := fun u t => by
    have k := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L) (fun t _ => (own_rate self sym sol t).hasDerivWithinAt) (fun t _ => ?_) (Set.mem_univ u) (Set.mem_univ t)
    · rwa [Real.norm_eq_abs] at k
    · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (acts_small _ _).trans ?_
      have a := total_size (le_refl ‖h‖) hG' f t
      have b := (own_small (ψ t)).trans (pow_le_pow_left₀ (norm_nonneg _) (vψ t) 2)
      have := mul_le_mul a b (norm_nonneg _) (by positivity)
      rw [hL]
      linarith
  have still : ∀ t, 0 ≤ t → t ≤ P → ‖own (ψ t) - own (ψ 0)‖ ≤ c / 4 + 2 * V * (K * P) * ε + L * (Real.pi / f) * (1 / J) := fun t t0 tP => by
    set b := ⌊t / (Real.pi / (J * f))⌋₊ with hb
    have τ0 : 0 < Real.pi / (J * f) := by positivity
    have b1 : (b : ℝ) * (Real.pi / (J * f)) ≤ t := (le_div_iff₀ τ0).mp (Nat.floor_le (by positivity))
    have b2 : t < (b + 1) * (Real.pi / (J * f)) := (div_lt_iff₀ τ0).mp (Nat.lt_floor_add_one _)
    have bJ : b ≤ 2 * J := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ τ0]
      refine tP.trans (le_of_eq ?_)
      rw [hP]
      push_cast
      field_simp
    have a := lip (b * (Real.pi / (J * f))) t
    rw [abs_of_nonneg (by linarith)] at a
    have a' : L * (t - b * (Real.pi / (J * f))) ≤ L * (Real.pi / f) * (1 / J) := by
      refine (mul_le_mul_of_nonneg_left (by linarith : t - b * (Real.pi / (J * f)) ≤ Real.pi / (J * f)) L0).trans (le_of_eq ?_)
      field_simp
    have k := close (b * (Real.pi / (J * f))) (by positivity)
    rw [show f * (b * (Real.pi / (J * f))) = b * (Real.pi / J) by field_simp] at k
    have k' := k.trans (mul_le_mul_of_nonneg_left (b1.trans tP) (by positivity : 0 ≤ K * ε))
    have o := Lawmoves.own_near (turn (-E * (b * (Real.pi / (J * f)))) • view (E / f) J φ (b * (Real.pi / J))) (ψ (b * (Real.pi / (J * f))))
    rw [own_turn (turn_norm _), norm_smul, turn_norm, one_mul] at o
    have o' := o.trans (mul_le_mul (add_le_add (v _) (vψ _)) k' (norm_nonneg _) (by positivity))
    rw [norm_sub_rev] at o'
    have z := marks b bJ
    rw [← start] at z
    have e : own (ψ t) - own (ψ 0) = (own (ψ t) - own (ψ (b * (Real.pi / (J * f))))) + (own (ψ (b * (Real.pi / (J * f)))) - own (view (E / f) J φ (b * (Real.pi / J)))) + (own (view (E / f) J φ (b * (Real.pi / J))) - own (ψ 0)) := by abel
    rw [e]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have : (V + V) * (K * ε * P) = 2 * V * (K * P) * ε := by ring
    linarith
  have must := turns (l * √(E / f)) ψ _ hσ hG' sol still
  have long : 1 - Q * ε ≤ ‖ψ 0‖ ^ 2 := by
    have k := (abs_le.mp (tells.even 0 (by omega))).1
    rw [left_size J0, Nat.cast_zero, zero_mul, ← start] at k
    linarith
  have m1 := mul_le_mul_of_nonneg_left long c0.le
  have m2 := mul_le_mul_of_nonneg_left εJ (by positivity : 0 ≤ c * Q + 2 * V * (K * P))
  have : X * (1 / J) = (c * Q + 2 * V * (K * P)) * (2 * (1 / J)) + L * (Real.pi / f) * (1 / J) := by rw [hX]; ring
  linarith

/-- **There is a clock with exclusive answers in a state that never changes.** The numbers `Q`, `y`, `J₀`, `a` and `b` do not depend on the strength `l` of a single quantum. For every small enough `l` there is a solution `φ` of the equation without time in which the wave has between `a / l ^ 2` and `b / l ^ 2` quanta. For every number `2 J` of marks from `2 J₀` on, up to twice the number of quanta, the marks tell the time of the matter, and the matter changes from mark to mark. -/
theorem clock [FiniteDimensional ℂ W] [Nontrivial W] {f : ℝ} (f0 : 0 < f) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) :
    ∃ (Q y a b l₀ : ℝ) (J₀ : ℕ), 0 ≤ Q ∧ 0 < y ∧ 0 < a ∧ 0 < b ∧ 0 < l₀ ∧ 2 ≤ J₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (φ : ℕ → W), Still f h ((l : ℂ) • d) E φ ∧ a ≤ l ^ 2 * (E / f) ∧ l ^ 2 * (E / f) ≤ b ∧
      ∀ J : ℕ, J₀ ≤ J → (J : ℝ) ≤ E / f → Tells f h d l E φ J (Q * (1 / (E / f) + 1 / (J : ℝ) ^ 2)) ∧ Differs (E / f) J φ y := by
  obtain ⟨a, b, l₀, a0, b0, l00, states⟩ := Onewave.there_are f0 self d
  obtain ⟨Q, Q0, tell⟩ := every_solution (W := W) f0 (norm_nonneg h) (by positivity : 0 ≤ ‖d‖ * √(b + 1))
  obtain ⟨y, J₀, y0, J2, change⟩ := every_change f0 (by positivity : 0 ≤ ‖d‖ * √(b + 1)) (Real.sqrt_pos.mpr a0) self sym apart
  refine ⟨Q, y, a, b, min l₀ 1, J₀, Q0, y0, a0, b0, lt_min l00 one_pos, J2, fun l l0 le => ?_⟩
  obtain ⟨E, φ, s, low, high⟩ := states l l0 (le.trans (min_le_left _ _))
  have l1 : l ^ 2 ≤ 1 := pow_le_one₀ l0.le (le.trans (min_le_right _ _))
  have hG : ‖(l : ℂ) • d‖ * √(E / f + 1) ≤ ‖d‖ * √(b + 1) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg l0.le, mul_comm l, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg d)
    nth_rw 1 [← Real.sqrt_sq l0.le]
    rw [← Real.sqrt_mul (sq_nonneg l)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hσ : √a ≤ l * √(E / f) := by
    nth_rw 1 [← Real.sqrt_sq l0.le]
    rw [← Real.sqrt_mul (sq_nonneg l)]
    exact Real.sqrt_le_sqrt low
  exact ⟨E, φ, s, low, high, fun J hJ JN => ⟨tell h d l E φ J self sym le_rfl hG s (J2.trans hJ) JN, change l E φ J hG hσ s hJ JN⟩⟩

/-- **As exact and as fine as one likes.** The matter changes by more than `y` in every round, and `y` is fixed. For every error `δ` there are solutions without time and dials whose marks are closer than the share `δ` of a round and tell the time up to the error `δ`. -/
theorem exact_clock [FiniteDimensional ℂ W] [Nontrivial W] {f : ℝ} (f0 : 0 < f) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) :
    ∃ y : ℝ, 0 < y ∧ ∀ δ : ℝ, 0 < δ → ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (φ : ℕ → W) (J : ℕ), 0 < J ∧ 1 / (2 * J : ℝ) ≤ δ ∧ Still f h ((l : ℂ) • d) E φ ∧ Tells f h d l E φ J δ ∧ Differs (E / f) J φ y := by
  obtain ⟨Q, y, a, b, l₀, J₀, Q0, y0, a0, b0, l00, J2, all⟩ := clock f0 self sym apart
  refine ⟨y, y0, fun δ δ0 => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * Q + 1) / δ)
  set J := J₀ + m with hJ
  have j1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
  have j : (0 : ℝ) < J := by linarith
  have mJ : (2 * Q + 1) / δ < J := hm.trans_le (by exact_mod_cast (by omega : m ≤ J))
  rw [div_lt_iff₀ δ0] at mJ
  refine ⟨min l₀ (√(a / J)), lt_min l00 (Real.sqrt_pos.mpr (by positivity)), fun l l0 le => ?_⟩
  obtain ⟨E, φ, s, low, -, tell⟩ := all l l0 (le.trans (min_le_left _ _))
  have l2 : l ^ 2 ≤ a / J := by
    have := pow_le_pow_left₀ l0.le (le.trans (min_le_right _ _)) 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have JN : (J : ℝ) ≤ E / f := by
    rw [le_div_iff₀ j] at l2
    exact le_of_mul_le_mul_left (l2.trans low) (by positivity : 0 < l ^ 2)
  obtain ⟨t, c⟩ := tell J (by omega) JN
  have small : Q * (1 / (E / f) + 1 / (J : ℝ) ^ 2) ≤ δ := by
    have e1 : 1 / (E / f) ≤ 1 / J := one_div_le_one_div_of_le j JN
    have e2 : 1 / (J : ℝ) ^ 2 ≤ 1 / J := one_div_le_one_div_of_le j (by nlinarith)
    have e3 : Q * (2 * (1 / J)) ≤ δ := by
      rw [← mul_assoc, mul_one_div, div_le_iff₀ j]
      linarith
    exact (mul_le_mul_of_nonneg_left (by linarith) Q0).trans e3
  refine ⟨E, φ, J, by omega, ?_, s, ⟨t.fits, by linarith [t.others], fun b hb => (t.even b hb).trans small, ?_⟩, c⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨ψ, sol, k⟩ := t.one
    exact ⟨ψ, sol, fun b => (k b).trans (mul_le_mul_of_nonneg_right small (by positivity))⟩

/-- **An atom with two levels.** Its levels have the distance `ω`, and it couples to the wave by its dipole. Nothing is left out of the interaction. For every error `δ` there is a state of atom and wave that never changes, in which the exclusive marks of the wave tell the time of the atom up to `δ`, and the atom changes from mark to mark by more than `y`. -/
theorem atom_clock {f ω : ℝ} (f0 : 0 < f) (ω0 : ω ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ ∀ δ : ℝ, 0 < δ → ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ (E : ℝ) (φ : ℕ → Lawstands.Two) (J : ℕ), 0 < J ∧ 1 / (2 * J : ℝ) ≤ δ ∧ Still f ((ω : ℂ) • Movedatom.upper) ((l : ℂ) • Inquanta.flip 1) E φ ∧ Tells f ((ω : ℂ) • Movedatom.upper) (Inquanta.flip 1) l E φ J δ ∧ Differs (E / f) J φ y := by
  haveI : FiniteDimensional ℂ Lawstands.Two := Evenatom.two_fin
  haveI : Nontrivial Lawstands.Two := Evenchance.two_more
  exact exact_clock f0 (by rw [LinearIsometryEquiv.map_smulₛₗ, Inquanta.upper_sym, Complex.conj_ofReal]) (Inquanta.flip_sym 1) (Atomintime.atom_apart ω0)

#print axioms scaled
#print axioms own_scaled
#print axioms good
#print axioms every_solution
#print axioms every_change
#print axioms clock
#print axioms exact_clock
#print axioms atom_clock
end Exactmarks
