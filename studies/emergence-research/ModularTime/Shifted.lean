import ModularTime.Transfer

/-! Remove the common carrier from a tangential relation. The
frequency derivative gives an unbounded function of the true date. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ} {J I : Type*} [Fintype I]

def character (r : I → ℝ) (t : ℝ) (i : I) := turn (r i * t)

theorem analytic_character (r : I → ℝ) :
    AnalyticOnNhd ℝ (character r) univ := by
  have ex : AnalyticOnNhd ℝ Complex.exp univ :=
    (analyticOnNhd_id (𝕜 := ℂ) (s := (univ : Set ℂ))).cexp.restrictScalars
  refine AnalyticOnNhd.pi (f := fun i t => turn (r i*t)) (fun i => ?_)
  unfold turn phase
  exact ex.comp (((Complex.ofRealCLM.analyticOnNhd univ).comp
    (analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id)) (mapsTo_univ _ _)).mul
    analyticOnNhd_const) (mapsTo_univ _ _)

variable {F : Sites d → ℝ} {T : J → ℝ}

def offsetList (F : Sites d → ℝ) (w : Sites d) := fun i => F i - F w

theorem shifted {w : Sites d} {v : J → ℝ}
    (h : tangent (T,F w) v ∈ hull F T) :
    ∃ a : Sites d → ℂ, ∀ j, dot a (character (offsetList F w) (T j)) = (v j : ℂ) := by
  obtain ⟨a,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  let b := 2*(π:ℂ)*Complex.I
  have p : b ≠ 0 := by unfold b;exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
  refine ⟨fun i => a i / b,fun j => ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero p (live F T w j))
  rw [dot_apply,mul_sum]
  have y := congrFun e j
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,tangent_apply] at y
  change _ = b * line F T w j * v j at y
  refine Eq.trans ?_ y
  apply sum_congr rfl
  intro i _
  have l : line F T w j * character (offsetList F w) (T j) i = line F T i j := by
    simp only [line,character,offsetList,turn,phase]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← l]
  field_simp

theorem growth (r : I → ℝ) (le : Fintype.card I + 1 ≤ n) :
    ∀ᵐ T : Fin n → ℝ, ∀ a : I → ℂ, ¬∀ i, dot a (character r (T i)) = (T i:ℂ) := by
  let f := fun t : ℝ => (character r t,(t:ℂ))
  have an : AnalyticOnNhd ℝ f univ :=
    (analytic_character r).prod (Complex.ofRealCLM.analyticOnNhd univ)
  have m : Module.finrank ℂ ((I → ℂ) × ℂ) ≤ n := by simpa [Module.finrank_prod] using le
  filter_upwards [Stability.span_curve an m] with T e
  intro a h
  let L : Module.Dual ℂ ((I → ℂ) × ℂ) :=
    (dot a).toLinearMap.comp (LinearMap.fst ℂ _ _) - LinearMap.snd ℂ _ _
  let s := ∑ i, ‖a i‖
  have z : dot a (character r (s+1)) = ((s+1:ℝ):ℂ) :=
    sub_eq_zero.mp (e L (fun i => sub_eq_zero.mpr (h i)) (s+1))
  rw [dot_apply] at z
  have b : ‖((s+1:ℝ):ℂ)‖ ≤ s := by
    rw [← z]
    exact (norm_sum_le _ _).trans (by simp [s,character,turn,modulus])
  rw [Complex.norm_real,Real.norm_eq_abs] at b
  linarith [le_abs_self (s+1)]

theorem generic_moving (F : Sites d → ℝ) (many : 2*(d+1) ≤ n) :
    ∀ᵐ T : Fin n → ℝ, moving F T := by
  have a := fun w : Sites d => growth (offsetList F w) (n := n)
    (by simp [Sites];omega)
  filter_upwards [ae_all_iff.mpr a] with T b
  intro w h
  obtain ⟨c,y⟩ := shifted h
  exact b w c y

end
end ModularTime.Comparison
