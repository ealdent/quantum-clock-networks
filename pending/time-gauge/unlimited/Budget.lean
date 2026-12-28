import Fields
import Wavelength

/- The energy of a curve that nearly solves the constraint, how fast it can change, and what this gives for all later sizes. The energy T has no upper bound. That
   does no harm, because T enters with a positive sign. -/
namespace Budget
open Complex Set Fields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : Submodule ℂ (ℝ → E)} {D : Set ℝ} {κ : ℝ → ℝ} {T T' : ℝ → Op E}

/-- Two forms for two curves. Both hardly change if the curves nearly solve the constraint. -/
noncomputable def form (T : ℝ → Op E) (x y X Y : ℝ → E) (s : ℝ) : ℂ := inner ℂ (y s) (Y s) + inner ℂ (x s) (X s + T s (X s))
noncomputable def flow (x y X Y : ℝ → E) (s : ℝ) : ℂ := inner ℂ (x s) (Y s) - inner ℂ (y s) (X s)

/-- X and Y solve the constraint up to F and G. -/
structure Nearly (V : Submodule ℂ (ℝ → E)) (D : Set ℝ) (κ : ℝ → ℝ) (T : ℝ → Op E) (X Y F G : ℝ → E) : Prop where
  X_in : X ∈ V
  first : ∀ s ∈ D, HasDerivWithinAt X ((κ s : ℂ) • Y s + F s) D s
  second : ∀ s ∈ D, HasDerivWithinAt Y (-((κ s : ℂ) • (X s + T s (X s))) + G s) D s

variable {x y f g X Y F G : ℝ → E}

theorem form_rate (sym : ∀ s ∈ D, (T s).IsSymmetric) (hT : Moves V D T T') (a : Nearly V D κ T x y f g) (b : Nearly V D κ T X Y F G) {s : ℝ} (hs : s ∈ D) :
    HasDerivWithinAt (form T x y X Y) (inner ℂ (x s) (T' s (X s)) + inner ℂ (x s + T s (x s)) (F s) + inner ℂ (y s) (G s) + inner ℂ (f s) (X s + T s (X s)) + inner ℂ (g s) (Y s)) D s := by
  have d1 := (a.second s hs).inner ℂ (b.second s hs)
  have d2 := (a.first s hs).inner ℂ ((b.first s hs).add ((hT X b.X_in _ b.first).2 s hs))
  refine (d1.add d2).congr_deriv ?_
  have e1 : inner ℂ (x s) (T s (F s)) = inner ℂ (T s (x s)) (F s) := (sym s hs _ _).symm
  have e2 : inner ℂ (x s) (T s (Y s)) = inner ℂ (T s (x s)) (Y s) := (sym s hs _ _).symm
  simp only [Pi.add_apply, map_add, map_smul, inner_add_right, inner_add_left, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, conj_ofReal, e1, e2]
  ring

theorem flow_rate (sym : ∀ s ∈ D, (T s).IsSymmetric) (a : Nearly V D κ T x y f g) (b : Nearly V D κ T X Y F G) {s : ℝ} (hs : s ∈ D) :
    HasDerivWithinAt (flow x y X Y) (inner ℂ (x s) (G s) - inner ℂ (y s) (F s) + inner ℂ (f s) (Y s) - inner ℂ (g s) (X s)) D s := by
  refine (((a.first s hs).inner ℂ (b.second s hs)).sub ((a.second s hs).inner ℂ (b.first s hs))).congr_deriv ?_
  have e1 : inner ℂ (x s) (T s (X s)) = inner ℂ (T s (x s)) (X s) := (sym s hs _ _).symm
  simp only [inner_add_right, inner_add_left, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, conj_ofReal, e1]
  ring

/-- The energy of a curve. -/
noncomputable def energy (T : ℝ → Op E) (X Y : ℝ → E) (s : ℝ) : ℝ := ‖Y s‖ ^ 2 + (inner ℂ (X s) (X s + T s (X s))).re

theorem energy_form (s : ℝ) : energy T X Y s = (form T X Y X Y s).re := by
  unfold energy form
  rw [add_re, inner_self_eq_norm_sq_to_K]; norm_cast

theorem energy_rate (sym : ∀ s ∈ D, (T s).IsSymmetric) (hT : Moves V D T T') (b : Nearly V D κ T X Y F G) {s : ℝ} (hs : s ∈ D) :
    HasDerivWithinAt (energy T X Y) ((inner ℂ (X s) (T' s (X s))).re + 2 * (inner ℂ (X s + T s (X s)) (F s)).re + 2 * (inner ℂ (Y s) (G s)).re) D s := by
  have h := form_rate sym hT b b hs
  have h2 := (reCLM.hasFDerivAt (x := form T X Y X Y s)).comp_hasDerivWithinAt s h
  have e : energy T X Y = reCLM ∘ form T X Y X Y := by funext s; exact energy_form s
  rw [e]
  refine h2.congr_deriv ?_
  have s1 : (inner ℂ (F s) (X s + T s (X s))).re = (inner ℂ (X s + T s (X s)) (F s)).re := inner_re_symm (𝕜 := ℂ) _ _
  have s2 : (inner ℂ (G s) (Y s)).re = (inner ℂ (Y s) (G s)).re := inner_re_symm (𝕜 := ℂ) _ _
  simp only [reCLM_apply, add_re, s1, s2]; ring

/-- **A bound for all later sizes.** The number c is for the start, v adds up the pushes f, and J is room for the waves that come in later. -/
theorem climb {Φ Φ' v f : ℝ → ℝ} {a b c J : ℝ} (ab : a ≤ b) (dΦ : ∀ s ∈ Icc a b, HasDerivWithinAt Φ (Φ' s) (Icc a b) s) (dv : ∀ s ∈ Icc a b, HasDerivWithinAt v (f s) (Icc a b) s)
    (f0 : ∀ s ∈ Icc a b, 0 ≤ f s) (J0 : 0 ≤ J) (le : ∀ s ∈ Icc a b, Φ' s ≤ 2 * Real.sqrt (Φ s) * f s) (pos : ∀ s ∈ Icc a b, 0 ≤ c + v s) (start : Φ a + J ≤ (c + v a) ^ 2) : Φ b + J ≤ (c + v b) ^ 2 := by
  have key : ∀ δ : ℝ, 0 < δ → Φ b + J ≤ (c + δ * (1 + (b - a)) + v b) ^ 2 := fun δ δ0 => by
    have h := image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => Φ s + J) (f' := Φ') (B := fun s => (c + δ * (1 + (s - a)) + v s) ^ 2) (B' := fun s => 2 * (c + δ * (1 + (s - a)) + v s) * (δ + f s)) (a := a) (b := b)
      (fun s hs => ((dΦ s hs).continuousWithinAt).add continuousWithinAt_const)
      (fun s hs => ((dΦ s ⟨hs.1, hs.2.le⟩).add_const J).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (by have := pos a ⟨le_rfl, ab⟩
          simp only [sub_self, add_zero, mul_one]; nlinarith)
      (fun s hs => by
        have := (dv s hs).continuousWithinAt
        exact ((continuousWithinAt_const.add ((continuous_const.mul (continuous_const.add (continuous_id.sub continuous_const))).continuousWithinAt)).add this).pow 2)
      (fun s hs => by
        have h1 : HasDerivWithinAt (fun s : ℝ => c + δ * (1 + (s - a))) δ (Icc a b) s := by
          have := (((((hasDerivAt_id s).sub_const a).const_add 1).const_mul δ).const_add c).hasDerivWithinAt (s := Icc a b)
          simpa using this
        have h2 := (h1.add (dv s ⟨hs.1, hs.2.le⟩)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
        have h3 := h2.mul h2
        refine (h3.congr_deriv ?_).congr (fun s _ => ?_) ?_
        · simp only [Pi.add_apply]; ring
        · simp only [Pi.mul_apply, Pi.add_apply]; ring
        · simp only [Pi.mul_apply, Pi.add_apply]; ring)
      (fun s hs e => by
        have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.le⟩
        have p1 : 0 < c + δ * (1 + (s - a)) + v s := by
          have := pos s hs'; have : 0 < δ * (1 + (s - a)) := mul_pos δ0 (by linarith [hs.1])
          linarith
        have p2 : Real.sqrt (Φ s) ≤ c + δ * (1 + (s - a)) + v s := Real.sqrt_le_iff.mpr ⟨p1.le, by linarith⟩
        have p3 := f0 s hs'
        calc Φ' s ≤ 2 * Real.sqrt (Φ s) * f s := le s hs'
          _ ≤ 2 * (c + δ * (1 + (s - a)) + v s) * f s := by gcongr
          _ < 2 * (c + δ * (1 + (s - a)) + v s) * (δ + f s) := by nlinarith)
      ⟨ab, le_rfl⟩
    exact h
  have l : Filter.Tendsto (fun δ : ℝ => (c + δ * (1 + (b - a)) + v b) ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds ((c + 0 * (1 + (b - a)) + v b) ^ 2)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, add_zero] at l
  exact ge_of_tendsto l (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => key δ hδ)

/-- The same with a power of the size as a weight. Expansion makes the energy fall if μ is positive. -/
theorem weighted {Φ Φ' v f P : ℝ → ℝ} {a b c J μ : ℝ} (a0 : 0 < a) (ab : a ≤ b) (dΦ : ∀ s ∈ Icc a b, HasDerivWithinAt Φ (Φ' s) (Icc a b) s) (dv : ∀ s ∈ Icc a b, HasDerivWithinAt v (f s) (Icc a b) s)
    (f0 : ∀ s ∈ Icc a b, 0 ≤ f s) (J0 : 0 ≤ J) (le : ∀ s ∈ Icc a b, Φ' s ≤ -(2 * μ / s) * Φ s + 2 * Real.sqrt (Φ s) * P s) (hP : ∀ s ∈ Icc a b, s ^ μ * P s ≤ f s)
    (pos : ∀ s ∈ Icc a b, 0 ≤ c + v s) (start : a ^ (2 * μ) * Φ a + J ≤ (c + v a) ^ 2) : b ^ (2 * μ) * Φ b + J ≤ (c + v b) ^ 2 := by
  refine climb (Φ := fun s => s ^ (2 * μ) * Φ s) ab (fun s hs => ((Wavelength.power_rate (2 * μ) (a0.trans_le hs.1)).hasDerivWithinAt).mul (dΦ s hs)) dv f0 J0 (fun s hs => ?_) pos start
  have sp := a0.trans_le hs.1
  have h1 : s ^ (2 * μ - 1) = s ^ (2 * μ) / s := by rw [Real.rpow_sub sp, Real.rpow_one]
  have h2 : s ^ (2 * μ) = (s ^ μ) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul sp.le]; congr 1; push_cast; ring
  have p := Real.rpow_pos_of_pos sp μ
  have h3 : Real.sqrt (s ^ (2 * μ) * Φ s) = s ^ μ * Real.sqrt (Φ s) := by rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq p.le]
  rw [h3, h1]
  have w := Real.sqrt_nonneg (Φ s)
  calc 2 * μ * (s ^ (2 * μ) / s) * Φ s + s ^ (2 * μ) * Φ' s ≤ 2 * μ * (s ^ (2 * μ) / s) * Φ s + s ^ (2 * μ) * (-(2 * μ / s) * Φ s + 2 * Real.sqrt (Φ s) * P s) := by gcongr; exact le s hs
    _ = 2 * (s ^ μ * Real.sqrt (Φ s)) * (s ^ μ * P s) := by rw [h2]; ring
    _ ≤ 2 * (s ^ μ * Real.sqrt (Φ s)) * f s := by gcongr; exact hP s hs

#print axioms form_rate
#print axioms flow_rate
#print axioms energy_rate
#print axioms climb
#print axioms weighted
end Budget
