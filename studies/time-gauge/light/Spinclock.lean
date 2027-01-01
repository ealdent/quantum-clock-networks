import Spinhistory
import Spinstates

/- **An ordinary turning body is a clock in a state that never changes.** A rigid body can turn about one axis. Its angular momentum is a whole number `n` of units, and its energy of turning is `f n ^ 2 / (2 N)`. So with `N` units it turns with the frequency `f`, and its moment of inertia is `N / f`. It acts on matter with finitely many levels through its angle `θ`, by `2 cos θ` times a quantity `d`. Nothing is left out of the interaction, and no light and no other field is needed.

Take any state of both with one exact energy near that of `N` units. Ask the body for the direction in which it turns and for one of `2 J` marks of its angle. These answers exclude each other (`Wavedial.exclusive`, `strangers`). **For each direction all marks have nearly the same chance, and the states of the matter at the marks are the moments of one solution of Schrödinger's equation** (`every_state`). If no state of the matter is left alone both by `h` and by `d`, the matter changes from mark to mark (`every_change`). There are such states for every large enough `N`, and the errors are as small as one likes (`body_clock`, `atom_clock`). In the two directions the marks are passed in the opposite order, and the state does not say which of them is the real one. -/
namespace Spinclock
open ContinuousLinearMap Nearnumber Wavedial Mustturn Spinnumber Spincourse Spinhistory
open OneTime (turn turn_norm)
open scoped ComplexConjugate
open Bodycourse Drifting Onedipole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The energy of a turning rigid body** with the angular momentum `n`, if it turns with the frequency `f` at the angular momentum `N`. -/
noncomputable def spin (f : ℝ) (N : ℕ) (n : ℤ) : ℝ := f * (n : ℝ) ^ 2 / (2 * N)

/-- The levels of a body near the angular momentum `N`. They grow at least evenly to both sides (`up`), the steps near `N` are `f` and change only slowly (`steps`), and the two directions are alike (`alike`). -/
structure Body (e : ℤ → ℝ) (f a κ : ℝ) (N : ℕ) : Prop where
  up : ∀ n : ℤ, a * |(|(n : ℝ)|) - N| ≤ |e n - e N|
  steps : ∀ n : ℕ, |bend e f (e N) N n| ≤ κ * ((n : ℝ) - N) ^ 2
  alike : ∀ n, e (-n) = e n

/-- A rigid body has such levels, and the steps change by `f / N`. -/
theorem rigid {f : ℝ} (f0 : 0 < f) {N : ℕ} (N0 : 0 < N) : Body (spin f N) f (f / 2) (f / (2 * N)) N where
  up n := by
    have p : (0 : ℝ) < N := by exact_mod_cast N0
    have e : spin f N n - spin f N N = (|(n : ℝ)| - N) * (f / 2 * ((|(n : ℝ)| + N) / N)) := by
      rw [spin, spin, ← sq_abs (n : ℝ)]
      push_cast
      field_simp
      ring
    rw [e, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [one_le_div p]
    linarith [abs_nonneg (n : ℝ)]
  steps n := by
    have p : (0 : ℝ) < N := by exact_mod_cast N0
    have e : bend (spin f N) f (spin f N N) N n = f / (2 * N) * ((n : ℝ) - N) ^ 2 := by
      rw [bend, spin, spin]
      push_cast
      field_simp
      ring
    rw [e, abs_of_nonneg (by positivity)]
  alike n := by rw [spin, spin]; push_cast; ring

theorem mirrored {e : ℤ → ℝ} {E : ℝ} {h d : W →L[ℂ] W} {φ : ℤ → W} (alike : ∀ n, e (-n) = e n) (s : Quiet e h d E φ) : Quiet e h d E (mirror φ) where
  one := (Equiv.neg ℤ).hasSum_iff.mpr s.one
  rule n := by
    have k := s.rule (-n)
    rw [alike] at k
    rw [mirror, k, acted, acted, mirror, mirror, mirror, show -(n - 1) = -n + 1 by ring, show -(n + 1) = -n - 1 by ring]
    abel

variable [CompleteSpace W]

/-- What is used of one direction, with constants `V` for the length and `K` for the rest. -/
theorem one_direction {f a D G H : ℝ} (a0 : 0 < a) (D0 : 0 ≤ D) (G0 : 0 ≤ G) (H0 : 0 ≤ H) : ∃ C V K : ℝ, 0 ≤ C ∧ 0 ≤ V ∧ 0 ≤ K ∧ ∀ (e : ℤ → ℝ) (κ : ℝ) (N J : ℕ) (h d : W →L[ℂ] W) (E : ℝ) (φ : ℤ → W), Body e f a κ N → 0 ≤ κ → adjoint h = h → adjoint d = d → ‖h‖ ≤ D → ‖d‖ ≤ G → |E - e N| ≤ H → Quiet e h d E φ → 0 < J → J < N →
    Sharp N C φ ∧ (∀ θ, ‖view N J (ahead φ) θ‖ ≤ V) ∧ ∃ ψ, Follows f h d N J (E - e N + f * N) (K * (κ + 1 / (J : ℝ) ^ 2)) (ahead φ) ψ := by
  obtain ⟨C, C0, near⟩ := near_spin (W := W) a0 D0 G0 H0 4
  obtain ⟨S, S0, add⟩ := squares_add
  refine ⟨C, C * S, C * (S + 16 * G), C0, by positivity, by positivity, fun e κ N J h d E φ body κ0 self sym hD hG hE s J0 le => ?_⟩
  have sharp : Sharp N C φ := near e h d φ E (e N) N body.up hE hD hG s.short fun n => Or.inr (s.rule n)
  exact ⟨sharp, Onehistory.view_size sharp.near C0 (add N _), follows self sym (fun n _ => s.rule n) (slack_small sharp C0 κ0 hG body.steps J0 le S0 (add N _))⟩

/-- **Every state with one exact energy tells the time by the angle of the body.** `share N J (ahead φ)` is the chance that the body is found turning forward with one of `2 J` angular momenta around `N`, and `share N J (ahead (mirror φ))` is the same for turning backward. Together they have nearly the chance one. The constant `Q` does not depend on the state, on the body or on the matter, but only on the bounds. -/
theorem every_state {f a D G H : ℝ} (f0 : 0 < f) (a0 : 0 < a) (D0 : 0 ≤ D) (G0 : 0 ≤ G) (H0 : 0 ≤ H) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (e : ℤ → ℝ) (κ : ℝ) (N J : ℕ) (h d : W →L[ℂ] W) (E : ℝ) (φ : ℤ → W), Body e f a κ N → 0 ≤ κ → adjoint h = h → adjoint d = d → ‖h‖ ≤ D → ‖d‖ ≤ G → |E - e N| ≤ H → Quiet e h d E φ → 2 ≤ J → J < N →
    share N J (ahead φ) + share N J (ahead (mirror φ)) ≤ 1 ∧ 1 - Q * (κ + 1 / (J : ℝ) ^ 2) ≤ share N J (ahead φ) + share N J (ahead (mirror φ)) ∧
      Shows f h d N J (E - e N + f * N) (ahead φ) (share N J (ahead φ)) (Q * (κ + 1 / (J : ℝ) ^ 2)) ∧ Shows f h d N J (E - e N + f * N) (ahead (mirror φ)) (share N J (ahead (mirror φ))) (Q * (κ + 1 / (J : ℝ) ^ 2)) := by
  obtain ⟨C, V, K, C0, V0, K0, all⟩ := one_direction (W := W) (f := f) a0 D0 G0 H0
  obtain ⟨S, S0, add⟩ := squares_both
  refine ⟨(1 + 4 * V) * (2 * Real.pi / f) * K + 4 * C ^ 2 * S, by positivity, fun e κ N J h d E φ body κ0 self sym hD hG hE s J2 le => ?_⟩
  have J0 : 0 < J := by omega
  have j : (0 : ℝ) < J := by exact_mod_cast J0
  obtain ⟨sharp, v1, ψ1, F1⟩ := all e κ N J h d E φ body κ0 self sym hD hG hE s J0 le
  obtain ⟨-, v2, ψ2, F2⟩ := all e κ N J h d E (mirror φ) body κ0 self sym hD hG hE (mirrored body.alike s) J0 le
  set ε := κ + 1 / (J : ℝ) ^ 2 with hε
  have ε0 : 0 ≤ ε := by positivity
  have most := both s sharp J2 le (add N)
  have b1 : 4 * C ^ 2 * S * (1 / (J : ℝ) ^ 2) ≤ 4 * C ^ 2 * S * ε := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left κ0) (by positivity)
  have x1 : 0 ≤ (1 + 4 * V) * (2 * Real.pi / f) * K * ε := by positivity
  have x2 : 0 ≤ 4 * C ^ 2 * S * ε := by positivity
  have more : ∀ {φ : ℕ → W} {p : ℝ}, Shows f h d N J (E - e N + f * N) φ p ((1 + 4 * V) * (2 * Real.pi / f) * (K * ε)) → Shows f h d N J (E - e N + f * N) φ p (((1 + 4 * V) * (2 * Real.pi / f) * K + 4 * C ^ 2 * S) * ε) := fun t => by
    have le : (1 + 4 * V) * (2 * Real.pi / f) * (K * ε) ≤ ((1 + 4 * V) * (2 * Real.pi / f) * K + 4 * C ^ 2 * S) * ε := by linarith
    obtain ⟨ψ, sol, k⟩ := t.one
    exact ⟨fun b hb => (t.even b hb).trans le, ψ, sol, fun b => (k b).trans (mul_le_mul_of_nonneg_right le (by positivity))⟩
  refine ⟨most.2, by linarith [most.1], more (shows F1 f0 J0.ne' (by positivity) V0 v1), more (shows F2 f0 J0.ne' (by positivity) V0 v2)⟩

/-- **The matter changes from mark to mark in every such state**, for each direction by at least a fixed part `y` of its chance. The numbers `y` and `Q` do not depend on the state and on the body. -/
theorem every_change [FiniteDimensional ℂ W] {f a H : ℝ} (f0 : 0 < f) (a0 : 0 < a) (H0 : 0 ≤ H) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) : ∃ y Q : ℝ, 0 < y ∧ 0 ≤ Q ∧ ∀ (e : ℤ → ℝ) (κ : ℝ) (N J : ℕ) (E : ℝ) (φ : ℤ → W), Body e f a κ N → 0 ≤ κ → |E - e N| ≤ H → Quiet e h d E φ → 0 < J → J < N →
    (∃ b < 2 * J, y * share N J (ahead φ) ≤ 2 * J * ‖own (left N J (ahead φ) b) - own (left N J (ahead φ) 0)‖ + Q * (κ + 1 / J)) ∧ ∃ b < 2 * J, y * share N J (ahead (mirror φ)) ≤ 2 * J * ‖own (left N J (ahead (mirror φ)) b) - own (left N J (ahead (mirror φ)) 0)‖ + Q * (κ + 1 / J) := by
  obtain ⟨C, V, K, C0, V0, K0, all⟩ := one_direction (W := W) (f := f) a0 (norm_nonneg h) (norm_nonneg d) H0
  obtain ⟨y, y0, must⟩ := must_turn self sym apart f0 one_pos (norm_nonneg d)
  have must' : ∀ (ψ : ℝ → W) (z : ℝ), Solves h d f 1 ψ → (∀ t, 0 ≤ t → t ≤ 2 * Real.pi / f → ‖own (ψ t) - own (ψ 0)‖ ≤ z) → y * ‖ψ 0‖ ^ 2 ≤ z := fun ψ z sol still => must 1 ψ z le_rfl (by rw [abs_one, one_mul]) sol still
  set A := (y * ((1 + 4 * V) * (2 * Real.pi / f)) + 2 * V * (2 * Real.pi / f)) * K with hA
  set B := 2 * (‖h‖ + 2 * ‖d‖) * V ^ 2 * (Real.pi / f) with hB
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  refine ⟨y, A + B, y0, by positivity, fun e κ N J E φ body κ0 hE s J0 le => ?_⟩
  have j : (0 : ℝ) < J := by exact_mod_cast J0
  have j1 : (1 : ℝ) ≤ J := by exact_mod_cast J0
  have one : ∀ φ : ℤ → W, Quiet e h d E φ → ∃ b < 2 * J, y * share N J (ahead φ) ≤ 2 * J * ‖own (left N J (ahead φ) b) - own (left N J (ahead φ) 0)‖ + (A + B) * (κ + 1 / J) := fun φ s => by
    obtain ⟨-, v, ψ, F⟩ := all e κ N J h d E φ body κ0 self sym le_rfl le_rfl hE s J0 le
    obtain ⟨b, hb, k⟩ := changes self sym F f0 J0.ne' (by positivity) V0 le_rfl v y0.le must'
    refine ⟨b, hb, k.trans (add_le_add le_rfl ?_)⟩
    have sq : κ + 1 / (J : ℝ) ^ 2 ≤ κ + 1 / J := add_le_add le_rfl (one_div_le_one_div_of_le j (by nlinarith))
    have m := mul_le_mul_of_nonneg_left sq A0
    have n := mul_nonneg B0 κ0
    have e1 : y * ((1 + 4 * V) * (2 * Real.pi / f) * (K * (κ + 1 / (J : ℝ) ^ 2))) + 2 * V * (2 * Real.pi / f) * (K * (κ + 1 / (J : ℝ) ^ 2)) = A * (κ + 1 / (J : ℝ) ^ 2) := by rw [hA]; ring
    rw [e1, ← hB]
    linarith
  exact ⟨one φ s, one (mirror φ) (mirrored body.alike s)⟩

/-- The mark `b` for a body that turns forward, as a state of the body on all angular momenta. -/
noncomputable def forward (N J b : ℕ) (n : ℤ) : ℂ := if 0 ≤ n then mark N J b n.toNat else 0

/-- The mark `b` for a body that turns backward. -/
noncomputable def backward (N J b : ℕ) (n : ℤ) : ℂ := forward N J b (-n)

/-- **The marks of the two directions exclude each other**, because they never share an angular momentum. Within one direction this is `Wavedial.exclusive`. -/
theorem strangers {N J : ℕ} (le : J < N) (b c : ℕ) (n : ℤ) : conj (forward N J b n) * backward N J c n = 0 := by
  unfold backward forward
  by_cases h1 : 0 ≤ n
  · by_cases h2 : 0 ≤ -n
    · have n0 : n = 0 := by omega
      subst n0
      have out : (0 : ℕ) ∉ block (N : ℝ) J := by
        rw [block_nat, Finset.mem_Ico]
        omega
      simp [mark, out]
    · rw [if_neg h2, mul_zero]
  · rw [if_neg h1, map_zero, zero_mul]

/-- **The body is a clock.** `φ` is the state of matter and body.
* `most`, `all`: the body turns forward or backward with one of the `2 J` angular momenta around `N`, up to the chance `δ`.
* `tells`, `tells_back`: in each direction the `2 J` marks tell the time of the matter up to `δ`. The error is for the whole state, so for a direction with a small chance it says little.
* `moves`, `moves_back`: in each direction the matter at some mark differs from the matter at the first mark by at least the part `y` of the chance of this direction, up to `δ`. -/
structure Clock (f : ℝ) (h d : W →L[ℂ] W) (N J : ℕ) (w : ℝ) (φ : ℤ → W) (y δ : ℝ) : Prop where
  most : share N J (ahead φ) + share N J (ahead (mirror φ)) ≤ 1
  all : 1 - δ ≤ share N J (ahead φ) + share N J (ahead (mirror φ))
  tells : Shows f h d N J w (ahead φ) (share N J (ahead φ)) δ
  tells_back : Shows f h d N J w (ahead (mirror φ)) (share N J (ahead (mirror φ))) δ
  moves : ∃ b < 2 * J, y * share N J (ahead φ) ≤ 2 * J * ‖own (left N J (ahead φ) b) - own (left N J (ahead φ) 0)‖ + δ
  moves_back : ∃ b < 2 * J, y * share N J (ahead (mirror φ)) ≤ 2 * J * ‖own (left N J (ahead (mirror φ)) b) - own (left N J (ahead (mirror φ)) 0)‖ + δ

omit [CompleteSpace W] in
theorem Shows.worse {f w p δ δ' : ℝ} {h d : W →L[ℂ] W} {N J : ℕ} {φ : ℕ → W} (t : Shows f h d N J w φ p δ) (le : δ ≤ δ') : Shows f h d N J w φ p δ' where
  even b hb := (t.even b hb).trans le
  one := by
    obtain ⟨ψ, sol, k⟩ := t.one
    exact ⟨ψ, sol, fun b => (k b).trans (mul_le_mul_of_nonneg_right le (by positivity))⟩

/-- Enough marks and a large enough angular momentum make both errors small. -/
theorem enough {f Q Q' δ J N : ℝ} (f0 : 0 < f) (Q0 : 0 ≤ Q) (Q0' : 0 ≤ Q') (j1 : 1 ≤ J) (le : J ≤ N) (mJ : (Q + Q' + 1) * (f + 1) < J * δ) : Q * (f / (2 * N) + 1 / J ^ 2) ≤ δ ∧ Q' * (f / (2 * N) + 1 / J) ≤ δ ∧ 1 / (2 * J) ≤ δ := by
  have j : 0 < J := by linarith
  have few : f / (2 * N) + 1 / J ≤ (f + 1) / J := by
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_left f0.le j (by linarith)) le_rfl
  have sq : f / (2 * N) + 1 / J ^ 2 ≤ f / (2 * N) + 1 / J := add_le_add le_rfl (one_div_le_one_div_of_le j (by nlinarith))
  set g := (f + 1) / J with hg
  have g0 : 0 < g := by positivity
  have top : (Q + Q' + 1) * g ≤ δ := by
    rw [hg, ← mul_div_assoc, div_le_iff₀ j]
    linarith
  have a := mul_nonneg Q0 g0.le
  have b := mul_nonneg Q0' g0.le
  have last : 1 / (2 * J) ≤ g := by
    rw [hg, div_le_div_iff₀ (by positivity) j]
    nlinarith
  have q1 := mul_le_mul_of_nonneg_left (sq.trans few) Q0
  have q2 := mul_le_mul_of_nonneg_left few Q0'
  refine ⟨by linarith, by linarith, by linarith⟩

omit [CompleteSpace W] in
theorem apart_times {h d : W →L[ℂ] W} (apart : Apart h d) {g : ℝ} (g0 : g ≠ 0) : Apart h ((g : ℂ) • d) := fun q one e1 ⟨c, hc⟩ => by
  have g1 : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g0
  refine apart q one e1 ⟨(g : ℂ)⁻¹ * c, ?_⟩
  rw [mul_smul, ← hc, ContinuousLinearMap.smul_apply, smul_smul, inv_mul_cancel₀ g1, one_smul]

/-- **A turning rigid body tells the time of matter in a state that never changes.** The body turns with the frequency `f`. The number `y > 0` depends only on the matter, on its interaction with the body and on `f`. For every error `δ` and every large enough angular momentum `N` there is a state with one exact energy, near that of `N` units of angular momentum, in which the marks of the body tell the time of the matter up to `δ`, with marks closer than the share `δ` of a round. -/
theorem body_clock [FiniteDimensional ℂ W] [Nontrivial W] {f : ℝ} (f0 : 0 < f) {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) : ∃ y : ℝ, 0 < y ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (E : ℝ) (φ : ℤ → W) (J : ℕ), 0 < J ∧ 1 / (2 * J : ℝ) ≤ δ ∧ |E - spin f N N| ≤ ‖h‖ + 2 * ‖d‖ ∧ Quiet (spin f N) h d E φ ∧ Clock f h d N J (E - spin f N N + f * N) φ y δ := by
  have H0 : 0 ≤ ‖h‖ + 2 * ‖d‖ := by positivity
  have a0 : 0 < f / 2 := by positivity
  obtain ⟨Q, Q0, tell⟩ := every_state (W := W) f0 a0 (norm_nonneg h) (norm_nonneg d) H0
  obtain ⟨y, Q', y0, Q0', change⟩ := every_change f0 a0 H0 self sym apart
  refine ⟨y, y0, fun δ δ0 => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((Q + Q' + 1) * (f + 1) / δ)
  set J := m + 2 with hJ
  have j1 : (1 : ℝ) ≤ J := by rw [hJ]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have j : (0 : ℝ) < J := by linarith
  have mJ : (Q + Q' + 1) * (f + 1) / δ < J := hm.trans_le (by rw [hJ]; push_cast; linarith)
  rw [div_lt_iff₀ δ0] at mJ
  refine ⟨J + 1, fun N hN => ?_⟩
  have le : J < N := hN
  have N0 : 0 < N := by omega
  have body := rigid f0 N0
  have selfs : ∀ v w, inner ℂ (h v) w = inner ℂ v (h w) := fun v w => by rw [← adjoint_inner_right, self]
  have syms : ∀ v w, inner ℂ (d v) w = inner ℂ v (d w) := fun v w => by rw [← adjoint_inner_right, sym]
  obtain ⟨E, φ, hE, s⟩ := Spinstates.there_is a0 body.up selfs syms
  have κ0 : 0 ≤ f / (2 * N) := by positivity
  obtain ⟨hi, lo, t1, t2⟩ := tell _ _ N J h d E φ body κ0 self sym le_rfl le_rfl hE s (by omega) le
  obtain ⟨⟨b, hb, m1⟩, c, hc, m2⟩ := change _ _ N J E φ body κ0 hE s (by omega) le
  obtain ⟨q1, q2, q3⟩ := enough f0 Q0 Q0' j1 (by exact_mod_cast le.le : (J : ℝ) ≤ N) mJ
  exact ⟨E, φ, J, by omega, q3, hE, s, ⟨hi, by linarith, Shows.worse t1 q1, Shows.worse t2 q1, ⟨b, hb, by linarith⟩, c, hc, by linarith⟩⟩

/-- **An atom with two levels beside a turning body.** Its levels have the distance `ω`, and it feels the angle of the body by its dipole. Nothing is left out of the interaction. For every error `δ` and every large enough angular momentum there is a state of both that never changes, in which the exclusive marks of the body tell the time of the atom up to `δ`, and the atom changes from mark to mark. -/
theorem atom_clock {f ω : ℝ} (f0 : 0 < f) (ω0 : ω ≠ 0) {g : ℝ} (g0 : g ≠ 0) : ∃ y : ℝ, 0 < y ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (E : ℝ) (φ : ℤ → Lawstands.Two) (J : ℕ), 0 < J ∧ 1 / (2 * J : ℝ) ≤ δ ∧ |E - spin f N N| ≤ ‖(ω : ℂ) • Movedatom.upper‖ + 2 * ‖(g : ℂ) • Inquanta.flip 1‖ ∧ Quiet (spin f N) ((ω : ℂ) • Movedatom.upper) ((g : ℂ) • Inquanta.flip 1) E φ ∧ Clock f ((ω : ℂ) • Movedatom.upper) ((g : ℂ) • Inquanta.flip 1) N J (E - spin f N N + f * N) φ y δ := by
  haveI : FiniteDimensional ℂ Lawstands.Two := Evenatom.two_fin
  haveI : Nontrivial Lawstands.Two := Evenchance.two_more
  exact body_clock f0 (by rw [LinearIsometryEquiv.map_smulₛₗ, Inquanta.upper_sym, Complex.conj_ofReal]) (by rw [LinearIsometryEquiv.map_smulₛₗ, Inquanta.flip_sym, Complex.conj_ofReal]) (apart_times (Atomintime.atom_apart ω0) g0)

#print axioms rigid
#print axioms mirrored
#print axioms one_direction
#print axioms every_state
#print axioms every_change
#print axioms strangers
#print axioms Shows.worse
#print axioms enough
#print axioms apart_times
#print axioms body_clock
#print axioms atom_clock
end Spinclock
