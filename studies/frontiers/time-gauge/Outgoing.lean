import Frontiers.time_gauge.extensions.Oscillator

/-! Select a purely growing solution with any prescribed asymptotic
coefficient. Complex conjugation exchanges the two directions. The
determinant of their coefficient matrix is the conserved current. -/
namespace SizeIVP
open Filter Topology Complex Never SizeRead
noncomputable section

theorem cancel (x u v w : ℂ) (r t : ℝ) (mass : ‖u‖^2 - ‖v‖^2 = 1) :
    let err := (r:ℂ)*x - (exp (-(I*t))*u + exp (I*t)*v)
    w * star u * err - w * v * star err =
      (r:ℂ) * (w * star u * x - w * v * star x) - exp (-(I*t))*w := by
  have a : star u * u - v * star v = 1 := by
    rw [star_def,conj_mul',mul_conj',← ofReal_pow,← ofReal_pow,← ofReal_sub,mass,ofReal_one]
  have b : star (exp (I*t)) = exp (-(I*t)) := by
    rw [star_def,← exp_conj,map_mul,conj_I,conj_ofReal,neg_mul]
  have c : star (exp (-(I*t))) = exp (I*t) := by rw [← b,star_star]
  dsimp only
  have e : star (r:ℂ) = r := by simp
  simp only [star_sub,star_add,star_mul',b,c,e]
  linear_combination -w * exp (-(I*t)) * a

theorem outgoing {k q E : ℝ} (hk : 0 < k) (hq : -1 < q) (he : 0 ≤ E) (w : ℂ) :
    ∃ f g, ODE (potential k q E) f g ∧
      Tendsto (fun s => (Real.sqrt (pace k q E s) : ℂ) * f s -
        exp (-(I * phase k q E s)) * w) atTop (𝓝 0) := by
  obtain ⟨f,g,h,r⟩ := oscillator k q E
  obtain ⟨u,v,b,c⟩ := splits hk hq he h.1 h.2
  refine ⟨_,_,combine h (conjugate h) (w * star u) (w * v),?_⟩
  have a := (b.const_mul (w * star u)).sub (b.star.const_mul (w * v))
  rw [star_zero,mul_zero,mul_zero,sub_zero] at a
  exact a.congr fun s => cancel _ _ _ _ _ _ (c.trans r)

def evolves (k q e : ℝ) (f g : ℝ → Triple) :=
  ∀ i, ODE (potential k q (level e i)) (fun s => f s i) (fun s => g s i)

theorem realize {k q e : ℝ} (hk : 0 < k) (hq : -1 < q) (he : 0 < e) (u : Triple) :
    ∃ f g, evolves k q e f g ∧ growing k q e u f := by
  have pos (i : Fin 3) : 0 ≤ level e i := by unfold level;positivity
  choose f g h a using fun i => outgoing hk hq (pos i) (u i)
  exact ⟨fun s i => f i s,fun s i => g i s,h,a⟩

end
end SizeIVP
