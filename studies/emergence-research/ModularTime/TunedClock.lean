import ModularTime.FiniteGibbs

/-! Physical realization of the tuned law. The energy origin need not
be its mean and the finite set need not be symmetric. -/
namespace ModularTime.Lattice
open Real Finset PathClock PathMoments Matrix DateBit SignalInfo SignalRead MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n d : ℕ} {L : ℝ}

variable {s : Finset ℤ}
def number (s : Finset ℤ) (i : Fin s.card) : ℤ := (s.equivFin.symm i).val

theorem recover (s : Finset ℤ) (f : ℤ → ℝ) :
    ∑ i, f (number s i) = ∑ k ∈ s, f k := by
  refine (s.equivFin.symm.sum_comp (fun k => f k.val)).trans ?_
  exact (Finset.sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl) f).symm

def clock (z : 0 ∈ s) (b : ℝ) : Clock s.card where
  energy := level ∘ number s
  p i := p s b (number s i)
  pos _ := div_nonneg (boltz_pos _ _).le (Zpos z _).le
  total := (recover s (p s b)).trans (normalize z b)

theorem second (C : Clock d) :
    C.variance ≤ ∑ i, C.p i * C.energy i ^ 2 := by
  have a (i) : C.p i * (C.energy i - C.mean) ^ 2 =
      C.p i * C.energy i ^ 2 - 2*C.mean*(C.p i*C.energy i) + C.p i*C.mean^2 := by ring
  have e : ∑ i, C.p i * C.energy i = C.mean := rfl
  unfold Clock.variance
  simp only [a,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,C.total,e]
  linarith only [sq_nonneg C.mean]

theorem supplies (z : 0 ∈ s) (lo : 0 < L)
    (h : ∀ b, 0 ≤ b → lead L < b*L^2 + log (Z s b)) :
    ∃ (n : ℕ) (_ : NeZero n) (C : Clock n) (μ : Measure Interval)
      (_ : IsProbabilityMeasure μ),
      (C.quiet (C.source.average μ) ∧ C.source.budget L ∧ lead L < C.source.information μ) := by
  obtain ⟨b,u,m,k⟩ := choose z lo
  let C := clock z b
  haveI : NeZero s.card := ⟨(card_pos.mpr ⟨0,z⟩).ne'⟩
  obtain ⟨μ,prob,eq⟩ := marginal C (number s)
    (fun _ _ e => s.equivFin.symm.injective (Subtype.ext e)) rfl
  refine ⟨s.card,inferInstance,C,μ,prob,?_,?_,?_⟩
  · intro i j n
    rw [eq,D,diagonal_apply_ne _ (fun x => n (congrArg _ x))]
  · apply (C.length_iff L).mpr
    apply (Real.sqrt_le_iff.mpr ⟨lo.le,?_⟩)
    have v : ∑ i, C.p i * C.energy i^2 = ∑ j ∈ s, p s b j * level j ^ 2 :=
      recover s (fun j => p s b j * level j ^ 2)
    apply (second C).trans
    rw [v,moment z L]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg m (Zpos z b).le)
  · have j := vNEntropy_eq_of_unitary_diag (C.source.positive μ).isHermitian 1 (by simp)
      (by simp) C.p (by simpa using eq)
    have v : ∑ i, C.p i * log (C.p i) = ∑ j ∈ s, p s b j * log (p s b j) :=
      recover s (fun j => p s b j * log (p s b j))
    simp only [Source.information,C.pure,integral_zero,sub_zero,j,v,entropy z L b k]
    exact h b u

end
end ModularTime.Lattice
