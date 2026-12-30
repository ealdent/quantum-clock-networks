import ModularTime.OnlyGround

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

theorem scalar {f : ℝ → ℂ} (m : Measurable f) (l : LocallyIntegrable f volume)
    (p : square 0 f) : ∀ᵐ x ∂line, f x = 0 := by
  by_contra w
  exact (passing p m l w).1 rfl

/-- With any accepted balanced vector as zero, all and only the
other balanced solutions lie on one real line. A complex three-ray
invariant recovers each signed interval, and each linear test on
one extra vector yields the indicated two-dimensional space. -/
theorem from_one_test {f : ℝ → ℂ} (u : balanced f) :
    ∃ g : ℝ → ℝ → ℂ, (∀ s, balanced (g s)) ∧ f =ᵐ[line] g 0 ∧
      (∀ k, balanced k → ∃! s, k =ᵐ[line] g s) ∧
      (∀ s t, (4*triangle (g s) (g t) - 1)⁻¹ = 1 + ((t-s:ℝ):ℂ)*Complex.I) ∧
      (∀ s (B : ℂ) (k : ℝ → ℂ), LocallyIntegrable k volume →
        (tangent 1 (g s) B k ↔ ∃ C : ℂ, ∀ᵐ x ∂line, k x = (B+C*x)*g s x)) ∧
      (∀ s t x, g (s+t) x = Complex.exp (-Complex.I*t*x) * g s x) := by
  obtain ⟨a,e⟩ := finds u
  refine ⟨fun s => wave (mark (a+s)),fun _ => balance _,by simpa using e,?_,?_,?_,?_⟩
  · intro k h
    obtain ⟨t,v⟩ := finds h
    refine ⟨t-a,by simpa using v,?_⟩
    intro r w
    have p : mark (a+r) = mark t := unique (w.symm.trans v)
    have b := congrArg Coordinate.t p
    dsimp [mark] at b
    linarith
  · intro s t
    have v := recovers (Filter.EventuallyEq.rfl (f := wave (mark (a+s))))
      (Filter.EventuallyEq.rfl (f := wave (mark (a+t))))
    rwa [add_sub_add_left_eq_sub] at v
  · intro s B k l
    have r : ∀ᵐ x ∂line, wave (mark (a+s)) x = 1 * Complex.exp (pole (mark (a+s))*x) :=
      Eventually.of_forall fun x => by simp [wave,mark]
    simpa [wave,mark] using plane (B := B) one_ne_zero r l
  · intro s t x
    simp only [wave,pole,mark,Complex.ofReal_add,Complex.ofReal_one,one_mul,← Complex.exp_add]
    congr 1
    ring

end ModularTime.RayModel
end
