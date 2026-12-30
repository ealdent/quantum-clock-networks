import ModularTime.SlicePositive

namespace ModularTime.Slices
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
open MeasureTheory Orientation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {h a d : ℝ} {N : ℕ} {F G : ℕ → ℂ}

def slow (F : ℕ → ℂ) (N : ℕ) :=
  ∀ i, i < N → ‖ray (F (i+1)) - ray (F 1)*ray (F i)‖ ≤ 1/8

theorem small_step (hx : Measurable X) (ha : 0 < a)
    (e : 2-2*‖rows μ X h 1‖ ≤ (a/16)^2)
    (amp : ∀ i, i ≤ N → a ≤ ‖rows μ X h i‖) :
    slow (rows μ X h) N := by
  intro i hi
  have q := roll μ hx (show 0 < a/16 by positivity) e i
  have p := normalized (d := 1/16) ha (amp (i+1) hi) (q.trans_eq (by ring))
  rw [ray_mul (by rw [unit]; norm_num) (ha.trans_le (amp _ hi.le)),
    show ray (ray (rows μ X h 1)) = ray (rows μ X h 1) from
      polar_unique _ _ (by rw [unit]; norm_num) (by rw [unit]; simp)] at p
  exact p.trans_eq (by ring)

theorem between (f : slow F N) (g : slow G N) (i : ℕ) (hi : i < N) :
    ‖combine F G (i+1) - phase ((combine F G 1).arg)*combine F G i‖ ≤ 1/4 := by
  have c : phase ((combine F G 1).arg) = combine F G 1 := by
    simpa [combined_unit,ray] using polar (combine F G 1)
  rw [c]
  let u := ray (F 1)*ray (F i)
  let v := ray (G 1)*ray (G i)
  rw [show combine F G (i+1) - combine F G 1*combine F G i =
    (ray (F (i+1))-u)*conj (ray (G (i+1))) + u*conj (ray (G (i+1))-v) by
      simp only [combine,u,v,map_sub,map_mul]
      ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,unit,mul_one,
    show ‖u‖ = 1 by simp [u,unit],one_mul]
  exact (add_le_add (f i hi) (g i hi)).trans_eq (by ring)

theorem unphase (z w : ℂ) (x : ℝ) (u : ‖w‖ ≤ 1) :
    ‖z-phase x*w‖ ≤ |‖z‖-‖w‖| + ‖ray z * conj (ray w) - phase x‖ := by
  have e : z-phase x*w =
      (↑‖z‖-↑‖w‖ : ℂ)*ray z + ↑‖w‖*((ray z * conj (ray w)-phase x)*ray w) := by
    rw [sub_mul,polar,sub_mul,rotate _ _ (unit _),mul_sub,← mul_assoc (↑‖w‖ : ℂ),
      mul_comm (↑‖w‖ : ℂ) (phase x),mul_assoc (phase x),polar]
    ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,unit,unit,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w),
    mul_one,mul_one]
  exact add_le_add (le_refl _) (mul_le_of_le_one_left (norm_nonneg _) u)

theorem solve (data : Fits N F G a d) (n : 0 < N) (hd : d ≤ 1/4)
    (f : slow F N) (g : slow G N) :
    ∃ c : ℝ, ∀ i, i ≤ N → ‖F i - phase (i*c) * G i‖ ≤ (4+3*π)*d := by
  have p : combine F G 0 = 1 := by simp [combine,data.start,data.initial,ray_one]
  obtain ⟨c,w⟩ := ray_test n data.err hd p (combined_unit F G) (between f g)
    (combined_tri data)
  refine ⟨c,fun i hi => ?_⟩
  exact (unphase _ _ _ (data.upper i)).trans
    ((add_le_add (size_error data i hi) (w i hi)).trans_eq (by ring))
end
end ModularTime.Slices
