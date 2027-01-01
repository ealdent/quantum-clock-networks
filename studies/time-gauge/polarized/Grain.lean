import Cuts
import Haze

/- **How finely the geometry can be seen.** Average the geometry on the axis over a haze in time. Applied to empty space the average is one wave, whose width is that of the haze. This is a state exactly when the haze is wider than half a unit, and its length gives the spread. -/
namespace Grain
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Pulse Blur Lone Cuts Haze
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

theorem empty_still (k : Ahead) (q : Waves) : ⟪empty, slide k q⟫_ℂ = ⟪empty, q⟫_ℂ := by
  have := slide_inner k.bar empty q
  rw [show slide k.bar empty = empty from move_vac _] at this
  rw [this, show k.bar.bar = k from Subtype.ext (Complex.conj_conj k.1)]

/-- What the metric says between a state and empty space. -/
theorem beside_empty (a b : Bool) (w : ℝ) {k : Ahead} (hk : 1 / 2 < k.1.re) (q : Waves) {v : Deep (1 / 2)} (hv : slide k q = v.1) : metric w a b v void = ⟪into q, lone a b (conj k.1 - w * Complex.I)⟫_ℂ := by
  have first : metric w a b v void = ⟪feel a b w v, empty⟫_ℂ := by
    rw [metric, void]
    simp only [feel_empty]
    cases b <;> simp
  have c : (conj k.1 - w * Complex.I) = (spot w k hk).bar.1 := by
    show _ = conj ((w : ℂ) * Complex.I + k.1)
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have r : 1 / 2 < (conj k.1 - w * Complex.I).re := by rw [c]; exact (spot w k hk).bar.2
  rw [first, feel_eq a b w v hk hv, ← inner_conj_symm, empty_still, lone_eq a b r, into.inner_map_map, ← inner_conj_symm q]
  congr 1
  have e : (⟨conj k.1 - w * Complex.I, r⟩ : Right) = (spot w k hk).bar := Subtype.ext c
  rw [e, adjoint, show (spot w k hk).bar.bar = spot w k hk from Subtype.ext (Complex.conj_conj _)]

/-- **Seen through a haze**, for every width of the haze. -/
theorem seen_haze (a b : Bool) {ε : ℝ} (e0 : 0 < ε) (τ : ℝ) {k : Ahead} (hk : 1 / 2 < k.1.re) (q : Waves) {v : Deep (1 / 2)} (hv : slide k q = v.1) : ∫ w, (haze ε τ w : ℂ) * metric w a b v void = ⟪into q, lone a b (conj k.1 + ε - τ * Complex.I)⟫_ℂ := by
  simp only [beside_empty a b _ hk q hv]
  let F : ℂ → ℂ := fun ζ => ⟪into q, lone a b (conj k.1 - ζ * Complex.I)⟫_ℂ
  have re : ∀ ζ : ℂ, (conj k.1 - ζ * Complex.I).re = k.1.re + ζ.im := fun ζ => by simp
  have d0 : 0 < k.1.re - 1 / 2 := by linarith
  have p := poisson (F := F) (δ := k.1.re - 1 / 2) (C := ‖into q‖ * (1 + 1 / (2 * (k.1.re - 1 / 2)))) d0
    ((known_smooth a b q).comp (f := fun ζ : ℂ => conj k.1 - ζ * Complex.I) (by fun_prop) fun ζ hζ => by
      have : -(k.1.re - 1 / 2) < ζ.im := hζ
      show 1 / 2 < (conj k.1 - ζ * Complex.I).re
      rw [re]
      linarith) (fun ζ hζ => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (lone_bounded a b d0 (by rw [re]; linarith)) (norm_nonneg _))) e0 τ
  refine p.trans ?_
  show ⟪into q, lone a b (conj k.1 - (τ + ε * Complex.I) * Complex.I)⟫_ℂ = _
  congr 2
  rw [add_mul, mul_assoc, Complex.I_mul_I]
  ring

/-- **To look at empty space makes one wave.** Average the entry `M^{ab}` over a haze of the width `ε`, more than half a unit, around the instant `τ`. Applied to empty space this gives one wave of the width `ε` that passes the axis at the instant `τ`. -/
theorem one_wave (a b : Bool) {ε : ℝ} (e : 1 / 2 < ε) (τ : ℝ) (v : Deep (1 / 2)) : ∫ w, (haze ε τ w : ℂ) * metric w a b v void = ⟪into v.1, lone a b (ε - τ * Complex.I)⟫_ℂ := by
  obtain ⟨k, hk, q, hq⟩ := v.2
  have r : 1 / 2 < ((ε : ℂ) - τ * Complex.I).re := by simpa using e
  have r' : 1 / 2 < (conj k.1 + ε - τ * Complex.I).re := by
    have : (conj k.1 + ε - τ * Complex.I).re = k.1.re + ε := by simp
    rw [this]
    linarith
  rw [seen_haze a b (by linarith) τ hk q hq, lone_eq a b r, lone_eq a b r', into.inner_map_map, into.inner_map_map, ← hq, slide_inner]
  congr 1
  refine (lone_moved a b k.bar ⟨_, r⟩ ⟨_, r'⟩ ?_).symm
  show (ε : ℂ) - τ * Complex.I + conj k.1 = conj k.1 + ε - τ * Complex.I
  ring

/-- **The spread of the geometry in empty space**: the mean of the square less the square of the mean. For the rate of a watch it is `1 / (2 ε - 1)`. It has no limit when the haze gets as narrow as half a unit. -/
theorem spread (a b : Bool) {ε : ℝ} (e : 1 / 2 < ε) (τ : ℝ) : ‖lone a b (ε - τ * Complex.I)‖ ^ 2 - ‖⟪into empty, lone a b (ε - τ * Complex.I)⟫_ℂ‖ ^ 2 = if a = b then 1 / (2 * ε - 1) else 2 * ε / ((2 * ε) ^ 2 - 1) := by
  have r : 1 / 2 < ((ε : ℂ) - τ * Complex.I).re := by simpa using e
  have r' : ((ε : ℂ) - τ * Complex.I).re = ε := by simp
  rw [lone_length a b r, lone_eq a b r, into.inner_map_map, vacuum_single, r']
  have : 2 * ε - 1 ≠ 0 := by linarith
  split_ifs
  · rw [norm_one]
    field_simp
    ring
  · rw [norm_zero]
    ring

/-- What one wave tells about empty space through a haze. -/
theorem seen_lone (a b : Bool) {ε : ℝ} (e0 : 0 < ε) (τ : ℝ) {z : ℂ} (h1 : 1 / 2 < z.re) (h2 : 1 < z.re) (m : create a b ⟨z, h1⟩ empty ∈ Deep (1 / 2)) :
    ∫ w, (haze ε τ w : ℂ) * metric w a b ⟨create a b ⟨z, h1⟩ empty, m⟩ void = conj (if a = b then (z + ε + τ * Complex.I) / (z + ε + τ * Complex.I - 1) else (z + ε + τ * Complex.I) / ((z + ε + τ * Complex.I) ^ 2 - 1)) := by
  have h' : |(1 / 2 : ℝ)| + 1 / 2 < z.re := by rw [half]; linarith
  have f := amount_far (1 / 2) z h'
  rw [half] at f
  have s := seen_haze a b e0 τ f (create a b (before (1 / 2) z h') empty) (v := ⟨_, m⟩) (lone_moved a b _ (before (1 / 2) z h') ⟨z, h1⟩ (sub_add_cancel _ _))
  have r1 := (before (1 / 2) z h').2
  have r2 : 1 / 2 < (conj (amount (1 / 2) z h').1 + ε - τ * Complex.I).re := by
    have : (conj (amount (1 / 2) z h').1 + ε - τ * Complex.I).re = (amount (1 / 2) z h').1.re + ε := by simp
    rw [this]
    linarith
  rw [show into (create a b (before (1 / 2) z h') empty) = lone a b (before (1 / 2) z h').1 from (lone_eq a b r1).symm, lone_inner a b r1 r2] at s
  have c : conj (before (1 / 2) z h').1 + (conj (amount (1 / 2) z h').1 + ε - τ * Complex.I) = conj (z + ε + τ * Complex.I) := by
    show conj (z - (amount (1 / 2) z h').1) + _ = _
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [c] at s
  rw [s]
  split_ifs <;> simp

/-- **A haze of half a unit or less is too fine.** Then the average, applied to empty space, is not a state. This stays true if one asks only about states whose high energies are damped as much as one likes. -/
theorem too_fine (a b : Bool) {ε : ℝ} (e0 : 0 < ε) (e : ε ≤ 1 / 2) (τ R : ℝ) (x : Space) : ¬∀ u : Deep (1 / 2), u.1 ∈ Deep R → ⟪into u.1, x⟫_ℂ = ∫ w, (haze ε τ w : ℂ) * metric w a b u void := fun h => by
  let κ : ℂ → ℂ := fun s => if a = b then s / (s - 1) else s / (s ^ 2 - 1)
  have ne : ∀ s : ℂ, 1 < s.re → s - 1 ≠ 0 ∧ s ^ 2 - 1 ≠ 0 := fun s hs => by
    have n1 : s - 1 ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
    have n2 : s + 1 ≠ 0 := fun e => by have := congrArg Complex.re e; simp at this; linarith
    exact ⟨n1, by rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]; exact mul_ne_zero n1 n2⟩
  have big : ∀ z : ℂ, |R| + 1 < z.re → ⟪x, lone a b z⟫_ℂ = κ (z + ε + τ * Complex.I) := fun z hz => by
    have h1 : 1 / 2 < z.re := by linarith [abs_nonneg R]
    have h2 : 1 < z.re := by linarith [abs_nonneg R]
    have m := lone_deep a b (1 / 2) z (by rw [half]; linarith)
    rw [lone_eq a b h1, ← inner_conj_symm, h ⟨_, m⟩ (lone_deep a b R z (by linarith)), seen_lone a b e0 τ h1 h2 m, Complex.conj_conj]
  have κd : DifferentiableOn ℂ (fun z : ℂ => κ (z + ε + τ * Complex.I)) {z | 1 - ε < z.re} := fun z hz => by
    have r : 1 < (z + ε + τ * Complex.I).re := by
      have : 1 - ε < z.re := hz
      simp
      linarith
    obtain ⟨n1, n2⟩ := ne _ r
    refine DifferentiableAt.differentiableWithinAt ?_
    simp only [κ]
    split_ifs
    · exact DifferentiableAt.div (by fun_prop) (by fun_prop) n1
    · exact DifferentiableAt.div (by fun_prop) (by fun_prop) n2
  have all := fun {z : ℂ} (hz : 1 - ε < z.re) => Ends.unique (((lone_fair a b).smooth x).mono fun w hw => show 1 / 2 < w.re by have : 1 - ε < w.re := hw; linarith) κd big hz
  -- close to the edge the two sides grow at different rates
  have grow : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 1 / 4 ≤ ‖x‖ ^ 2 * (δ ^ 2 + δ / 2) := fun δ d0 d1 => by
    let z : ℂ := (1 - ε + δ : ℝ) - τ * Complex.I
    have zr : z.re = 1 - ε + δ := by simp [z]
    have eq := all (z := z) (by rw [zr]; linarith)
    have s : z + ε + τ * Complex.I = ((1 + δ : ℝ) : ℂ) := by simp only [z]; push_cast; ring
    simp only [s] at eq
    have low : 1 / (2 * δ) ≤ ‖κ ((1 + δ : ℝ) : ℂ)‖ := by
      simp only [κ]
      split_ifs
      · rw [show ((1 + δ : ℝ) : ℂ) / (((1 + δ : ℝ) : ℂ) - 1) = (((1 + δ) / δ : ℝ) : ℂ) by push_cast; rw [add_sub_cancel_left], Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) d0]
        nlinarith
      · rw [show ((1 + δ : ℝ) : ℂ) / (((1 + δ : ℝ) : ℂ) ^ 2 - 1) = (((1 + δ) / ((1 + δ) ^ 2 - 1) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by nlinarith)), div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
    have hz : 1 / 2 < z.re := by rw [zr]; linarith
    have len : ‖lone a b z‖ ^ 2 ≤ 1 + 1 / (2 * δ) := lone_square_bounded a b d0 (by rw [zr]; linarith)
    have up : ‖κ ((1 + δ : ℝ) : ℂ)‖ ^ 2 ≤ ‖x‖ ^ 2 * (1 + 1 / (2 * δ)) := by
      rw [← eq]
      calc _ ≤ (‖x‖ * ‖lone a b z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ‖x‖ ^ 2 * ‖lone a b z‖ ^ 2 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left len (by positivity)
    have both := (pow_le_pow_left₀ (by positivity) low 2).trans up
    have := mul_le_mul_of_nonneg_right both (sq_nonneg δ)
    have e1 : (1 / (2 * δ)) ^ 2 * δ ^ 2 = 1 / 4 := by field_simp; norm_num
    have e2 : ‖x‖ ^ 2 * (1 + 1 / (2 * δ)) * δ ^ 2 = ‖x‖ ^ 2 * (δ ^ 2 + δ / 2) := by field_simp
    rwa [e1, e2] at this
  have := grow (1 / (8 * (‖x‖ ^ 2 + 1))) (by positivity) (by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg ‖x‖])
  have n : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  generalize ‖x‖ ^ 2 = N at this n
  have b1 : N * ((1 / (8 * (N + 1))) ^ 2 + 1 / (8 * (N + 1)) / 2) = N / (64 * (N + 1) ^ 2) + N / (16 * (N + 1)) := by
    field_simp
    ring
  rw [b1] at this
  have b2 : N / (64 * (N + 1) ^ 2) ≤ 1 / 64 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have b3 : N / (16 * (N + 1)) ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

#print axioms empty_still
#print axioms beside_empty
#print axioms seen_haze
#print axioms one_wave
#print axioms spread
#print axioms seen_lone
#print axioms too_fine
end Grain
