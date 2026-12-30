import ModularTime.RailLimit

noncomputable section
namespace ModularTime.Transport
open Filter Topology

def table (K : ℝ → ℂ) (B : ℝ → ℝ) (t : ℝ) (x : ℂ) := ‖K t + (B t:ℂ)*x‖^2

theorem solve {K L : ℂ} {a b : ℝ} (d : cross K L≠0)
    (u : |(a*L.im-b*K.im)/cross K L| < 1/2)
    (v : |(b*K.re-a*L.re)/cross K L| < 1/2) :
    ∃ W : ℂ, dot K W=a ∧ dot L W=b ∧ ‖W‖<1 := by
  let W : ℂ := ⟨(a*L.im-b*K.im)/cross K L,(b*K.re-a*L.re)/cross K L⟩
  refine ⟨W,?_,?_,?_⟩
  · simp only [dot,W]
    field_simp
    unfold cross
    ring
  · simp only [dot,W]
    field_simp
    unfold cross
    ring
  have t := Complex.norm_le_abs_re_add_abs_im W
  exact lt_of_le_of_lt t (by simp only [W];linarith)

theorem cross_slope {K : ℝ → ℂ} {c : ℂ} (h : HasDerivAt K c 0) :
    HasDerivAt (fun t => cross (K t) (K (2*t))) (cross (K 0) c) 0 := by
  have r := real_part h
  have i := imag_part h
  have e := (r.mul (twice i)).sub (i.mul (twice r))
  convert e using 1
  simp only [cross,mul_zero]
  ring

/-- The same small pair of increments works simultaneously for all
possible values of the unknown characteristic function in the disk. -/
theorem two_readings {K : ℝ → ℂ} {B : ℝ → ℝ} {c : ℂ}
    (h : HasDerivAt K c 0) (d : cross (K 0) c ≠ 0)
    (g : HasDerivAt B 0 0) (z : B 0=0)
    (w : ∀ᶠ t in 𝓝[>] (0:ℝ), B t≠0 ∧ B (2*t)≠0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      table K B t x = table K B t y →
      table K B (2*t) x = table K B (2*t) y → x=y := by
  have r := real_part h
  have i := imag_part h
  have x : HasDerivAt (fun t => B t*(K (2*t)).im-B (2*t)*(K t).im) 0 0 := by
    simpa [z,Pi.sub_def,Pi.mul_def] using (g.mul (twice i)).sub ((twice g).mul i)
  have y : HasDerivAt (fun t => B (2*t)*(K t).re-B t*(K (2*t)).re) 0 0 := by
    simpa [z,Pi.sub_def,Pi.mul_def] using ((twice g).mul r).sub (g.mul (twice r))
  have a := cross_slope h
  have c0 : cross (K 0) (K (2*0))=0 := by simp [cross,mul_comm]
  filter_upwards [w,zero_ratio x a (by simp [z]) c0 d,zero_ratio y a (by simp [z]) c0 d]
      with t m p q
  obtain ⟨W,kw,lw,n⟩ := solve p.1 p.2 q.2
  intro u v hu hv
  exact unique p.1 kw lw m.1 m.2 n hu hv

end ModularTime.Transport

