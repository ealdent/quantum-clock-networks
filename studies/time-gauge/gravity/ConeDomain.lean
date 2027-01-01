import ConeChange
import ConeClassical

/-! # Finite domains of dependence on a noncompact shape line -/
noncomputable section
namespace ADM.Cone.KG
open Set
open scoped Interval
set_option maxHeartbeats 650000

variable {U : ℝ × ℝ → ℝ} {v : ℝ} {g h : ℝ → ℂ}

theorem compact_threshold {g : ℝ → ℂ} (hg : HasCompactSupport g) :
    ∃ R, ∀ x, R < |x| → g x = 0 := by
  obtain ⟨R,hR⟩ := hg.isBounded.exists_norm_le
  exact ⟨R,fun x hx => image_eq_zero_of_notMem_tsupport
    (fun h => (not_le.mpr hx) (by simpa [Real.norm_eq_abs] using hR x h))⟩

theorem null_mem (v t x : ℝ) :
    (null v (t,x)).1 ∈ Icc (x-|v*t|) (x+|v*t|) ∧
    (null v (t,x)).2 ∈ Icc (x-|v*t|) (x+|v*t|) := by
  have ha := le_abs_self (v*t)
  have hb := neg_le_abs (v*t)
  simp only [null, mem_Icc]
  constructor <;> constructor <;> linarith

def evolution (v : ℝ) (U : ℝ × ℝ → ℝ) (g h : ℝ → ℂ) : Field :=
  series (coefficient v U) (data v g h) ∘ null v

theorem vanished (hu : ContDiff ℝ 1 U) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) {t x : ℝ}
    (hg0 : ∀ r ∈ Icc (x-|v*t|) (x+|v*t|), g r = 0)
    (hh0 : ∀ r ∈ Icc (x-|v*t|) (x+|v*t|), h r = 0) :
    evolution v U g h (t,x) = 0 :=
  series_zero_on v (coefficient_c1 v hu).continuous hg hh hg0 hh0
    (null_mem v t x).1 (null_mem v t x).2

theorem evolution_supported (v : ℝ) (hu : ContDiff ℝ 1 U) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) (sg : HasCompactSupport g) (sh : HasCompactSupport h) :
    Supported (evolution v U g h) := by
  obtain ⟨R,hR⟩ := compact_threshold sg
  obtain ⟨S,hS⟩ := compact_threshold sh
  intro T
  refine ⟨max R S + |v| * T, fun t x ht hx => ?_⟩
  have h0 (y : ℝ) (hy : y ∈ Icc (x-|v*t|) (x+|v*t|)) : max R S < |y| := by
    have hm : |v*t| ≤ |v| * T := by rw [abs_mul]; gcongr
    have h' : |x-y| ≤ |v*t| := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h'' : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
    linarith
  exact vanished hu hg hh (fun y hy => hR y ((le_max_left _ _).trans_lt (h0 y hy)))
    (fun y hy => hS y ((le_max_right _ _).trans_lt (h0 y hy)))

theorem evolution_c2 (v : ℝ) (hu : ContDiff ℝ 1 U) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) : ContDiff ℝ 2 (evolution v U g h) :=
  (series_c2 v (coefficient_c1 v hu) hg hh).comp (f := null v) (by unfold null; fun_prop)

theorem evolution_eq (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) (p : ℝ × ℝ) :
    dt (dt (evolution v U g h)) p = (v:ℂ)^2 * dx (dx (evolution v U g h)) p -
      (U p:ℂ) * evolution v U g h p :=
  (wave_iff (series_c2 v (coefficient_c1 v hu) hg hh) hv U).mpr
    (series_mixed v (coefficient_c1 v hu) hg hh) p

theorem evolution_solves (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) (sg : HasCompactSupport g) (sh : HasCompactSupport h) :
    Solves v U (evolution v U g h) :=
  ⟨evolution_c2 v hu hg hh, evolution_eq hv hu hg hh, evolution_supported v hu hg hh sg sh⟩

theorem null_zero (v x : ℝ) : null v (0,x) = (x,x) := by simp [null]

theorem evolution_trace (v : ℝ) (hu : ContDiff ℝ 1 U) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) (x : ℝ) : evolution v U g h (0,x) = g x := by
  rw [evolution, Function.comp_apply, null_zero, series_diag v (coefficient_c1 v hu) hg hh]

theorem evolution_velocity (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 1 h) (x : ℝ) : dt (evolution v U g h) (0,x) = h x := by
  have hw := series_c2 v (coefficient_c1 v hu) hg hh
  simp only [evolution, null_dt (hw.differentiable (by norm_num)), null_zero]
  exact series_velocity hv (coefficient_c1 v hu) hg hh x

#print axioms compact_threshold
#print axioms null_mem
#print axioms vanished
#print axioms evolution_supported
#print axioms evolution_c2
#print axioms evolution_eq
#print axioms evolution_solves
#print axioms evolution_trace
#print axioms evolution_velocity
end ADM.Cone.KG
