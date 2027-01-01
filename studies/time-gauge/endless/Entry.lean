import Crowd
import Exact
import Mathlib.Analysis.Calculus.Deriv.Inv

/- A sequence of waves that enter one after the other while the universe grows.
   From its entry on, the share of a wave in the energy of the universe falls. -/
namespace Entry
open Filter Topology Complex Quiet Crowd

/-- What the universe contains apart from the matter. The background energy is
    k² s^(2q). The wave j has the wave number κ j and enters at the size S j in
    the bell curve z j. After that its bell curve obeys the equation that a
    quantum field obeys in a universe with the given expansion. -/
structure Sky where
  (k q r c : ℝ)
  (κ S : ℕ → ℝ)
  (z : ℕ → ℝ → ℂ)
  k0 : 0 < k
  r0 : 0 ≤ r
  c0 : 0 ≤ c
  fast : 2 * r + 1 < 3 * q
  one : 1 ≤ S 0
  mono : Monotone S
  z0 : ∀ j s, S j ≤ s → 0 < (z j s).re
  before : ∀ j s, s ≤ S j → z j s = z j (S j)
  cont : ∀ j, ContinuousOn (z j) (Set.Ici (S j))
  moves : ∀ j s, S j < s → HasDerivAt (z j) (I * ((k * s ^ q : ℝ) : ℂ) * lam (c / k ^ 2 * s ^ (-2 * q - 2)) (1 / k ^ 2 * s ^ (r - 2 * q) * κ j ^ 2) (z j s)) s

namespace Sky
variable (w : Sky)

noncomputable def pace (s : ℝ) : ℝ := w.k * s ^ w.q
noncomputable def b₁ (s : ℝ) : ℝ := w.c / w.k ^ 2 * s ^ (-2 * w.q - 2)
noncomputable def b₂ (s : ℝ) : ℝ := 1 / w.k ^ 2 * s ^ (w.r - 2 * w.q)
noncomputable def b₃ (s : ℝ) : ℝ := 1 / w.k ^ 2 * s ^ (-2 * w.q)
/-- How strongly the shape of wave j acts. -/
noncomputable def β (s : ℝ) (j : ℕ) : ℝ := w.b₂ s * w.κ j ^ 2

/-- The share of wave j in the energy of the background, and that at its entry. -/
noncomputable def part (j : ℕ) (s : ℝ) : ℝ := share (w.b₁ s) (w.β s j) (w.z j s)
noncomputable def first (j : ℕ) : ℝ := w.part j (w.S j)

variable {w}

theorem q0 : 1 / 3 < w.q := by have := w.fast; have := w.r0; linarith
theorem γ0 : 0 < 2 * w.q - w.r := by have := w.fast; have := w.r0; linarith
theorem S1 (j : ℕ) : 1 ≤ w.S j := w.one.trans (w.mono (Nat.zero_le j))
theorem late {j : ℕ} {s : ℝ} (h : w.S j ≤ s) : 0 < s := by linarith [S1 (w := w) j]

theorem b_pos {s : ℝ} (h : 0 < s) : 0 ≤ w.b₁ s ∧ 0 ≤ w.b₂ s ∧ 0 ≤ w.b₃ s := by
  have := w.c0
  have p : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos h p
  have p1 := p (-2 * w.q - 2)
  have p2 := p (w.r - 2 * w.q)
  have p3 := p (-2 * w.q)
  simp only [b₁, b₂, b₃]
  exact ⟨by positivity, by positivity, by positivity⟩

theorem β_pos {s : ℝ} (h : 0 < s) (j : ℕ) : 0 ≤ w.β s j := mul_nonneg (b_pos h).2.1 (sq_nonneg _)

theorem part_nonneg {j : ℕ} {s : ℝ} (h : w.S j ≤ s) : 0 ≤ w.part j s := share_nonneg (b_pos (late h)).1 (β_pos (late h) j) (w.z0 j s h)

/-- How the powers change. -/
theorem fall {C p s : ℝ} (h : 0 < s) : HasDerivAt (fun s : ℝ => C * s ^ p) (p * (C * s ^ p) / s) s := by
  refine ((Exact.power p h).const_mul C).congr_deriv ?_
  rw [Real.rpow_sub h, Real.rpow_one]; ring

/-- What wave j loses while the universe grows. -/
noncomputable def loss (w : Sky) (j : ℕ) (s : ℝ) : ℝ := share ((2 * w.q + 2) * w.b₁ s / s) ((2 * w.q - w.r) * w.β s j / s) (w.z j s)

theorem loss_bounds {j : ℕ} {s : ℝ} (h : w.S j ≤ s) : (2 * w.q - w.r) / s * w.part j s ≤ w.loss j s ∧ w.loss j s ≤ (2 * w.q + 2) / s * w.part j s := by
  have s0 := late h
  have b := (b_pos (w := w) s0).1
  have b' := β_pos (w := w) s0 j
  have m := mean_pos (w.z0 j s h)
  have r0 := w.r0
  unfold loss part share
  constructor
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ m.le
    have : (2 * w.q - w.r) * (w.b₁ s * ‖w.z j s‖ ^ 2) ≤ (2 * w.q + 2) * (w.b₁ s * ‖w.z j s‖ ^ 2) := by gcongr; linarith
    have e1 : (2 * w.q - w.r) / s * (w.b₁ s * ‖w.z j s‖ ^ 2 + w.β s j) = ((2 * w.q - w.r) * (w.b₁ s * ‖w.z j s‖ ^ 2) + (2 * w.q - w.r) * w.β s j) / s := by ring
    have e2 : (2 * w.q + 2) * w.b₁ s / s * ‖w.z j s‖ ^ 2 + (2 * w.q - w.r) * w.β s j / s = ((2 * w.q + 2) * (w.b₁ s * ‖w.z j s‖ ^ 2) + (2 * w.q - w.r) * w.β s j) / s := by ring
    rw [e1, e2]
    gcongr
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ m.le
    have : (2 * w.q - w.r) * w.β s j ≤ (2 * w.q + 2) * w.β s j := by gcongr; linarith
    have e1 : (2 * w.q + 2) / s * (w.b₁ s * ‖w.z j s‖ ^ 2 + w.β s j) = ((2 * w.q + 2) * (w.b₁ s * ‖w.z j s‖ ^ 2) + (2 * w.q + 2) * w.β s j) / s := by ring
    have e2 : (2 * w.q + 2) * w.b₁ s / s * ‖w.z j s‖ ^ 2 + (2 * w.q - w.r) * w.β s j / s = ((2 * w.q + 2) * (w.b₁ s * ‖w.z j s‖ ^ 2) + (2 * w.q - w.r) * w.β s j) / s := by ring
    rw [e1, e2]
    gcongr

/-- **The share changes only because the universe grows**, and not because the
    wave swings. -/
theorem part_moves {j : ℕ} {s : ℝ} (h : w.S j < s) : HasDerivAt (w.part j) (-w.loss j s) s := by
  have s0 := late h.le
  have zp := w.z0 j s h.le
  have d := w.moves j s h
  have eα : w.c / w.k ^ 2 * s ^ (-2 * w.q - 2) = w.b₁ s := rfl
  have eβ : 1 / w.k ^ 2 * s ^ (w.r - 2 * w.q) * w.κ j ^ 2 = w.β s j := rfl
  have eω : w.k * s ^ w.q = w.pace s := rfl
  rw [eα, eβ, eω] at d
  set D := I * ((w.pace s : ℝ) : ℂ) * lam (w.b₁ s) (w.β s j) (w.z j s) with hD
  have dr : HasDerivAt (fun s => (w.z j s).re) D.re s := reCLM.hasFDerivAt.comp_hasDerivAt s d
  have di : HasDerivAt (fun s => (w.z j s).im) D.im s := imCLM.hasFDerivAt.comp_hasDerivAt s d
  have n : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have d1 : HasDerivAt w.b₁ ((-2 * w.q - 2) * w.b₁ s / s) s := fall s0
  have d2 : HasDerivAt (fun s => w.β s j) ((w.r - 2 * w.q) * w.b₂ s / s * w.κ j ^ 2) s := (show HasDerivAt w.b₂ _ s from fall s0).mul_const _
  have e : w.part j = fun s => (w.b₁ s * ((w.z j s).re ^ 2 + (w.z j s).im ^ 2) + w.β s j) * (2 * (w.z j s).re)⁻¹ := by
    funext t; simp only [part, share, mean, n]
  rw [e]
  have ne : 2 * (w.z j s).re ≠ 0 := by positivity
  refine (((d1.mul ((dr.pow 2).add (di.pow 2))).add d2).mul ((dr.const_mul 2).inv ne)).congr_deriv ?_
  have Dr : D.re = w.pace s * w.b₁ s * (2 * (w.z j s).re * (w.z j s).im) := by
    rw [hD, lam]
    simp only [mul_re, mul_im, I_re, I_im, sub_re, sub_im, ofReal_re, ofReal_im, pow_two]; ring
  have Di : D.im = w.pace s * (w.β s j - w.b₁ s * ((w.z j s).re ^ 2 - (w.z j s).im ^ 2)) := by
    rw [hD, lam]
    simp only [mul_re, mul_im, I_re, I_im, sub_re, sub_im, ofReal_re, ofReal_im, pow_two]; ring
  rw [Dr, Di]
  simp only [loss, share, mean, n, β, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.inv_apply]
  field_simp
  ring

theorem pow_cont {a : ℝ} (a0 : 0 < a) (p : ℝ) : ContinuousOn (fun s : ℝ => s ^ p) (Set.Ici a) :=
  fun _ ht => (Exact.power p (a0.trans_le ht)).continuousAt.continuousWithinAt

theorem part_cont (j : ℕ) : ContinuousOn (w.part j) (Set.Ici (w.S j)) := by
  have S0 : 0 < w.S j := late le_rfl
  have cz := w.cont j
  have cb1 : ContinuousOn w.b₁ (Set.Ici (w.S j)) := continuousOn_const.mul (pow_cont S0 _)
  have cb2 : ContinuousOn (fun s => w.β s j) (Set.Ici (w.S j)) := (continuousOn_const.mul (pow_cont S0 _)).mul continuousOn_const
  refine ((cb1.mul (cz.norm.pow 2)).add cb2).mul ((continuousOn_const.mul (continuous_re.comp_continuousOn cz)).inv₀ fun t ht => ?_)
  have := w.z0 j t ht
  simp only [Function.comp]; positivity

/-- **From its entry on, the share of a wave falls** at least like s^(r-2q). -/
theorem part_le {j : ℕ} {s : ℝ} (h : w.S j ≤ s) : w.part j s ≤ w.first j * w.S j ^ (2 * w.q - w.r) * s ^ (w.r - 2 * w.q) := by
  set γ := 2 * w.q - w.r with hγ
  have s0 := late h
  have S0 : 0 < w.S j := late le_rfl
  have pos : ∀ t, w.S j ≤ t → 0 < t := fun t ht => late ht
  have pw : ∀ p : ℝ, ContinuousOn (fun s : ℝ => s ^ p) (Set.Ici (w.S j)) := pow_cont S0
  have cp := part_cont (w := w) j
  have anti : AntitoneOn (fun t => w.part j t * t ^ γ) (Set.Ici (w.S j)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (cp.mul (pw γ)) (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Ici] at ht
    · exact ((part_moves ht).mul (Exact.power γ (pos t (le_of_lt ht)))).differentiableAt.differentiableWithinAt
    · have t0 := pos t (le_of_lt ht)
      have d := (part_moves ht).mul (Exact.power γ t0)
      have e := d.deriv
      rw [show (fun t => w.part j t * t ^ γ) = w.part j * fun t => t ^ γ from rfl, e, Real.rpow_sub t0 γ 1, Real.rpow_one]
      have l := (loss_bounds (le_of_lt ht)).1
      rw [← hγ] at l
      have tp : 0 < t ^ γ := Real.rpow_pos_of_pos t0 _
      have : -w.loss j t * t ^ γ + w.part j t * (γ * (t ^ γ / t)) = -((w.loss j t - γ / t * w.part j t) * t ^ γ) := by ring
      rw [this]
      have := mul_nonneg (sub_nonneg.mpr l) tp.le
      linarith
  have a := anti (Set.mem_Ici.mpr le_rfl) h h
  simp only at a
  have tp : 0 < s ^ γ := Real.rpow_pos_of_pos s0 _
  have e : w.r - 2 * w.q = -γ := by rw [hγ]; ring
  rw [e, Real.rpow_neg s0.le, ← div_eq_mul_inv, le_div_iff₀ tp]
  exact a

/-- The share of a wave can never be below that of the lowest state. At its entry
    this is √c κ S^(r/2-1) / (k² S^(2q)). -/
theorem first_low (j : ℕ) : Real.sqrt (w.b₁ (w.S j) * w.β (w.S j) j) ≤ w.first j :=
  share_low (b_pos (late le_rfl)).1 (β_pos (late le_rfl) j) (w.z0 j _ le_rfl)

end Sky

#print axioms Sky.part_moves
#print axioms Sky.part_le
#print axioms Sky.first_low
end Entry
