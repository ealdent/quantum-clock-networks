import ModularTime.Rotation

/-! Sharp stationary mixed-clock capacity for Borel dates, arbitrary
energy multiplicities, arbitrary signal rank, and actual Bures length.
The reference clock and information functional are exactly those of
the earlier pure-clock and mixed-decision studies. -/
namespace ModularTime.Physical
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo SignalRead MeasureTheory Real DateBit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace ComplexConjugate
noncomputable section
variable {d : ℕ} {C : Clock d} {L : ℝ}
variable (R : Orbit C) (μ : Measure Interval) [IsProbabilityMeasure μ]

theorem keep_diagonal (V : Frame (Fin d)) (v : C.quiet V.val) (i : Fin d) :
    (V.valᴴ * R.init * V.val) i i = (V.valᴴ * R.avg μ * V.val) i i := by
  simp only [Matrix.mul_apply,Finset.sum_mul,conjTranspose_apply]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases p : C.energy k = C.energy i
  · by_cases q : C.energy l = C.energy i
    · rw [R.kept μ (q.trans p.symm)]
    simp [v l i q]
  simp [v k i p]

theorem simultaneous [NeZero d] (quiet : C.quiet (R.avg μ)) :
    ∃ (F : Clock d) (S : Orbit F), S.avg μ = D F.p ∧
      S.path.information μ = R.path.information μ ∧
      ∀ x, R.path.budget x → S.path.budget x := by
  let h := R.positive μ
  let V := Basis.frame C h
  let p := Basis.mass C h
  have v : C.quiet V.val := fun _ _ n => Basis.off C h n
  have e : V.valᴴ * R.avg μ * V.val = D p := Basis.diagonalizes C h quiet
  have m : ∑ i, p i = 1 := by
    have q := congrArg Matrix.trace e
    rw [trace_mul_cycle,right,Matrix.one_mul,R.normalized] at q
    apply Complex.ofReal_injective
    simpa [D,trace,diag_apply] using q.symm
  have a (i) : 0 ≤ p i := (Basis.positive C h (C.energy i)).eigenvalues_nonneg ⟨i,rfl⟩
  let F : Clock d := ⟨C.energy,p,a,m⟩
  have z (i) : (V.valᴴ * R.init * V.val) i i = (p i:ℂ) := by
    rw [keep_diagonal R μ V v,e,D,diagonal_apply_eq]
  let S : Orbit F := ⟨_,R.ps.conjTranspose_mul_mul_same V.val,z⟩
  refine ⟨F,S,?_,same_information V R S μ v rfl rfl,fun _ => angle_budget V R S v rfl rfl⟩
  exact (rotate_cells V R S v rfl rfl (fun x => ∫ t : Interval,
    PathClock.wave (x*t.val) ∂μ) (R.avg_cell μ) (S.avg_cell μ)).trans e

variable [NeZero d]

theorem any_length (h : C.quiet (R.avg μ)) (b : R.path.budget L) :
    R.path.information μ ≤ log 2 - 1/2 + 2*(L/π)^2 := by
  obtain ⟨F,S,p,e,u⟩ := simultaneous R μ h
  exact e.ge.trans (all S μ p (u L b))

/-- Every positive-budget optimizer saturates the Bures budget, and
the original Borel date law is exactly half at each endpoint. -/
theorem stationary (h : C.quiet (R.avg μ)) (b : R.path.budget L) (hi : L ≤ π/2) :
    R.path.information μ ≤ Clock.ceiling L ∧
      (0 < L → R.path.information μ = Clock.ceiling L →
        μ = balanced ∧ ∀ l, R.path.budget l → L ≤ l) := by
  obtain ⟨F,S,p,e,u⟩ := simultaneous R μ h
  refine ⟨e.ge.trans (bound S μ p (u L b) hi),fun lo opt => ?_⟩
  obtain ⟨law,y⟩ := rigid S μ p (u L b) lo hi (e.trans opt)
  exact ⟨law,fun l a => y l (u l a)⟩

omit [NeZero d] in
theorem pure_path (C : Clock d) : (Orbit.pure C).path = C.source := by
  unfold Orbit.path Clock.source
  rw [Source.mk.injEq]
  exact funext (Orbit.pure_state C)

omit [NeZero d] in
theorem optimum (lo : 0 ≤ L) (hi : L ≤ π/2) :
    let F := Clock.pairClock L
    let S := Orbit.pure F
    F.quiet (S.avg balanced) ∧ S.path.budget L ∧ S.path.information balanced = Clock.ceiling L ∧
    ∀ (n : ℕ) [NeZero n] (B : Clock n) (Y : Orbit B)
        (ν : Measure Interval) [IsProbabilityMeasure ν],
      B.quiet (Y.avg ν) → Y.path.budget L → Y.path.information ν ≤ Clock.ceiling L := by
  intro F S
  have a : S.path = F.source := pure_path F
  have m := Clock.optimum L lo hi
  refine ⟨?_,?_,?_,fun _ _ B Y ν _ h b => (stationary Y ν h b hi).1⟩
  · rw [Orbit.avg,a];exact m.1
  · rw [a];exact m.2.1
  · rw [a];exact m.2.2.1

end
end ModularTime.Physical
