import ModularTime.Legs

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

/-- A vector in the complement of the distinguished ray. The product
vector must lie in the range of the isometry and phase is fixed
by the inner product with its preimage. -/
def reading (f : ℝ → ℂ) : Prop :=
  unit f ∧ ∃ (g : ℝ → ℂ) (r : ℝ), lift f g ∧ 0 < r ∧ dot f g = r

structure Coordinate where
  a : ℝ
  t : ℝ
  pos : 0 < a

def pole (p : Coordinate) : ℂ := -(p.a:ℂ)^2/2 - p.t*Complex.I
def wave (p : Coordinate) (x : ℝ) : ℂ := p.a * Complex.exp (pole p * x)

theorem damp (p : Coordinate) : (pole p).re = -p.a^2/2 := by
  simp [pole,pow_two]

theorem choose_phase {f g : ℝ → ℂ} {A z : ℂ} (v : lift f g)
    (p : ∀ᵐ x ∂line, f x = A * Complex.exp (z*x)) {r : ℝ} (b : 0 < r) (e : dot f g = r) :
    A = ‖A‖ := by
  rw [tilt v p] at e
  have w : 0 ≤ weight f := integral_nonneg (fun _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  have l : weight f ≠ 0 := by
    intro n
    simp [n] at e
    exact Complex.ofReal_ne_zero.mpr b.ne' e.symm
  have k := (eq_div_iff (Complex.ofReal_ne_zero.mpr l)).mpr e
  rw [k,← Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg b.le w)]

theorem label {f : ℝ → ℂ} (hf : Measurable f) (hl : LocallyIntegrable f volume)
    (r : reading f) : ∃ p, f =ᵐ[line] wave p := by
  obtain ⟨m,g,d,v,b,e⟩ := r
  obtain ⟨A,z,k,h⟩ := exponential hf hl
    ⟨fun u => g u / Real.sqrt u, v⟩ (active m)
  have ka := choose_phase v h b e
  let p := Coordinate.mk ‖A‖ (-z.im) (norm_pos_iff.mpr k)
  have v1 : pole p = z := by
    apply Complex.ext
    · rw [damp]
      dsimp [p]
      rw [amplitude m h,Real.sq_sqrt (by linarith [decays m h])]
      ring
    simp [p,pole,pow_two]
  refine ⟨p,?_⟩
  filter_upwards [h] with x u
  rw [u,wave,v1]
  exact congrArg (fun a : ℂ => a * Complex.exp (z*x)) ka

end ModularTime.RayModel
end
