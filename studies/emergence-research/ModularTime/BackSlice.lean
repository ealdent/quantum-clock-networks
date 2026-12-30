import ModularTime.BackLater

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {f g : Table} {m n : ℕ}

def Choice (f g : Table) (n : ℕ) :=
  ∀ w : Word, w.length=n → (f w).re = (g w).re ∧ (f w).im^2 = (g w).im^2

theorem Choice.aimed (h : Choice f g n) (d : Bool) : Choice f (orient d g) n := by
  cases d with
  | false => exact h
  | true =>
    intro w hw
    simpa [orient] using h w hw

theorem Choice.pick (h : Choice f g n) {w : Word} (hw : w.length=n) :
    ∃ d, f w = orient d g w := by
  obtain ⟨a,b⟩ := h w hw
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with e|e
  · exact ⟨false,Complex.ext a e⟩
  · exact ⟨true,Complex.ext a (e.trans (Complex.conj_im _).symm)⟩

theorem Choice.shift (h : Choice f g n) (af : Fixed f) (b : Varies g m)
    {w : Word} (hw : w.length=n) (le : n ≤ m) (hw' : f w=g w) (s : ℝ) :
    f (moved w s) = g (moved w s) := by
  have cg := b (swept w) (by simp [hw,le])
  simp only [at_swept] at cg
  have sq (t : ℝ) : (g (moved w t)).im^2 = (g (moved w 0)).im^2 := by
    rw [moved_zero,← hw',← (h _ (by simp [hw])).2,af]
  have e := two_points (Complex.continuous_im.comp cg) sq s
  simp only [Function.comp_apply,moved_zero] at e
  refine Complex.ext (h _ (by simp [hw])).1 ?_
  rw [af,hw',e]

theorem choose_weighted {x y w : ℝ → ℂ} (a : AnalyticLine x) (b : Continuous y)
    (cw : AnalyticLine w) (nw : w 0 ≠ 0)
    (byw : AnalyticLine (fun t => w t * y t))
    (ch : ∀ t, (x t).re=(y t).re ∧ (x t).im^2=(y t).im^2)
    (same : x 0=y 0) (ne : (x 0).im ≠ 0) : x 1=y 1 := by
  have diff : (x 0).im ≠ -(y 0).im := by
    intro h
    rw [← same] at h
    exact ne (by linarith)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), (x t).im ≠ -(y t).im :=
    (isOpen_ne_fun (im_line a).continuous (Complex.continuous_im.comp b).neg).mem_nhds diff
  have eq : (fun t => w t * x t) =ᶠ[𝓝 (0:ℝ)] (fun t => w t * y t) := by
    refine near.mono (fun t ht => ?_)
    exact congrArg (w t * ·) (Complex.ext (ch t).1
      ((sq_eq_sq_iff_eq_or_eq_neg.mp (ch t).2).resolve_right ht))
  have an : AnalyticLine (fun t => w t * x t) := cw.mul a
  have e := an.eq_of_eventuallyEq byw eq
  exact cancel_line cw nw a.continuous b
    (fun t ht => mul_left_cancel₀ ht (congrFun e t)) 1

end ModularTime.ReturnTest

