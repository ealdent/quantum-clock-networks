import ClockFlow.Rim

/-! Holomorphic sides of the deformed rectangles. Functions may be
extended continuously by clamping each imaginary part to the allowed
half-plane. Only interior complex derivatives enter. -/
noncomputable section
namespace ClockFlow.Tube
open Complex Filter Topology Set MeasureTheory Metric
variable {s : Set ℂ} {z w d : ℂ} {a b h x y : ℝ}
variable {F G : ℂ × ℂ → ℂ} {n : ℕ}

structure Face (h : ℝ) (F : ℂ × ℂ → ℂ) : Prop where
  sign : pole h
  cont : Continuous F
  diff : ∀ z w : ℂ, 0 < h*z.im → 0 < h*w.im → DifferentiableAt ℂ F (z,w)

def integrand (n : ℕ) (F : ℂ × ℂ → ℂ) (d z : ℂ) := z^n * F (z,warp d z)

namespace Face
variable (g : Face h F)
include g

theorem joint (n : ℕ) (e : d ∈ oval) (q : panel h z) :
    ContinuousAt (Function.uncurry (integrand n F)) (d,z) := by
  have u := no_pole e (height g.sign q).1
  have := g.cont
  unfold Function.uncurry integrand warp
  fun_prop (disch := exact u)

theorem vertical (n : ℕ) (e : |a| < 1) (q : panel h z) (k : z.im ≠ 0) :
    DifferentiableAt ℂ (integrand n F a) z := by
  have u := height g.sign q
  have y := no_pole ((real_oval _).mpr e) u.1
  have p := g.diff z (warp a z) (by rw [u.2]; exact abs_pos.mpr k) (inner g.sign q k e)
  have r : DifferentiableAt ℂ (fun z : ℂ => (z,warp a z)) z := by
    unfold warp
    fun_prop (disch := exact y)
  exact ((differentiableAt_id).pow n).mul (p.comp z r)

theorem boundary (n : ℕ) (b : rim h z) :
    DifferentiableOn ℂ (fun d => integrand n F d z) oval := by
  by_cases f : z.im = 0
  · rcases corner g.sign b f with rfl | rfl
    · apply (differentiableOn_const (c := (0:ℂ)^n * F (0,0))).congr
      intro d e
      rw [integrand,(endpoints e).1]
    apply (differentiableOn_const (c := (1:ℂ)^n * F (1,1))).congr
    intro d e
    rw [integrand,(endpoints e).2]
  intro d e
  have u := height g.sign b.1
  have y := no_pole e u.1
  have p := g.diff z (warp d z) (by rw [u.2]; exact abs_pos.mpr f) (outer g.sign b f e)
  have r : DifferentiableAt ℂ (fun d : ℂ => (z,warp d z)) d := by
    unfold warp
    fun_prop (disch := exact y)
  exact ((differentiableAt_const (z^n)).mul (p.comp d r)).differentiableWithinAt

theorem line (n : ℕ) {L : ℝ → ℂ} (t : Continuous L) (r : ∀ x ∈ uIcc a b, rim h (L x)) :
    AnalyticOnNhd ℂ (fun d => ∫ x in a..b, integrand n F d (L x)) oval := by
  apply along open_oval (fun d x => integrand n F d (L x)) _
    (fun x k => g.boundary n (r x k))
  intro x hx
  exact ((g.joint n hx.1 (r _ hx.2).1).comp (x := x)
    (continuousAt_fst.prodMk (t.continuousAt.comp continuousAt_snd))).continuousWithinAt

end Face
end ClockFlow.Tube
