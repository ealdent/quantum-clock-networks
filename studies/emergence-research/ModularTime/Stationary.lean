import ModularTime.RiskCoordinates

/-! Exact reduction of the physical date law. Both the von Neumann
entropy and a witness to an actual nonzero coherence are retained. -/
namespace ModularTime.Physical
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo SignalRead MeasureTheory Real DateBit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace ComplexConjugate
noncomputable section
variable {d : ℕ} {C : Clock d} {L : ℝ}
open ClockStationary
variable (R : Orbit C)

theorem constant_entropy (t : Interval) :
    R.path.entropy t = Mixed.entropy (spectrum R) := by
  let U : Frame (Fin d) := ⟨_, C.unitary t.val⟩
  let V := R.ps.isHermitian.eigenvectorUnitary
  let Z : Frame (Fin d) := U * V
  apply vNEntropy_eq_of_unitary_diag _ Z.val (left _) (right _)
  change U.val * R.init * U.valᴴ = U.val * V.val * D (spectrum R) * (U.val * V.val)ᴴ
  have s : R.init = V.val * D (spectrum R) * V.valᴴ := spec R.ps.isHermitian
  rw [s,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable (μ : Measure Interval) [IsProbabilityMeasure μ]

theorem equal_information [NeZero d] (h : R.avg μ = D C.p) (V : Frame (Fin d)) :
    R.path.information μ = (experiment R V).information := by
  rw [Source.information,info]
  simp [constant_entropy,Measure.real]
  exact vNEntropy_eq_of_unitary_diag _ 1 (by simp) (by simp) C.p (by simpa using h)

theorem active_pair {i j : supp C.p}
    (a : Mixed.dot (mark R i) (mark R j) ≠ 0) :
    R.init i.val j.val ≠ 0 ∧ R.init j.val i.val ≠ 0 := by
  have n : R.init j.val i.val ≠ 0 := by
    intro z
    rw [overlap,z,zero_div] at a
    exact a rfl
  refine ⟨fun z => n ?_,n⟩
  have g := R.ps.isHermitian.apply j.val i.val
  simpa [z] using g.symm

theorem cancel (h : R.avg μ = D C.p) {i j : Fin d} (ne : i ≠ j) (e : R.init i j ≠ 0) :
    C.energy i ≠ C.energy j ∧ (∫ t : Interval,
      PathClock.wave ((C.energy i-C.energy j)*t.val) ∂μ) = 0 := by
  have z : R.avg μ i j = 0 := by rw [h,D,diagonal_apply_ne _ ne]
  have n : C.energy i ≠ C.energy j := fun u => e ((R.kept μ u).symm.trans z)
  rw [R.avg_cell] at z
  exact ⟨n,(mul_eq_zero.mp z).resolve_left e⟩

theorem endpoint (h : R.avg μ = D C.p) {i j : supp C.p} (ne : i ≠ j)
    (a : Mixed.dot (mark R i) (mark R j) ≠ 0)
    (m : |levels C i-levels C j| = 1) : μ = balanced := by
  have v : i.val ≠ j.val := fun g => ne (Subtype.ext g)
  obtain ⟨u,w⟩ := active_pair R a
  apply Clock.endpoint_law
  unfold levels at m
  rw [← sub_div,abs_div,abs_of_pos pi_pos,div_eq_iff pi_ne_zero,one_mul] at m
  rcases (abs_eq pi_pos.le).mp m with e|e
  · rw [← e]; exact (cancel R μ h v u).2
  rw [show π = C.energy j.val-C.energy i.val by linarith]
  exact (cancel R μ h v.symm w).2

theorem date_zeros [NeZero d] (h : R.avg μ = D C.p) :
    ∃ n, ∃ A : Dates (Fin (n+1)), Mixed.Coupled A (levels C) (mark R) := by
  obtain ⟨n,_,t,p,_,hp,sp,e,_⟩ := R.path.nodes μ
  have same : R.avg (tickets t p) = R.avg μ := by
    rw [show R.avg μ = (R.path.sample t).mix p from e.symm]
    ext i j
    simp only [Orbit.avg,Source.average,Matrix.of_apply,integral_tickets t hp,
      Ensemble.mix,Matrix.sum_apply,smul_apply,smul_eq_mul,Source.sample,Function.comp_apply,
      Complex.real_smul]
  refine ⟨n,Clock.folded t hp sp,unit_mark R,?_⟩
  intro i j ne a
  have v : i.val ≠ j.val := fun g => ne (Subtype.ext g)
  have k := (cancel R μ h v (active_pair R a).1).1
  have z : R.avg (tickets t p) i.val j.val = 0 := by
    rw [same,h,D,diagonal_apply_ne _ v]
  rw [R.avg_cell,integral_tickets t hp] at z
  have m := (mul_eq_zero.mp z).resolve_left (active_pair R a).1
  refine ⟨fun u => k ((div_left_inj' pi_ne_zero).mp u),?_⟩
  have q := congrArg (fun z : ℂ => (PathClock.wave (-(C.energy i.val-C.energy j.val)/2)*z).re) m
  simp only [Finset.mul_sum,mul_smul_comm,Complex.re_sum,Complex.smul_re,smul_eq_mul,
    mul_zero,Complex.zero_re] at q
  have scale : ∀ a b r : ℝ, cos ((a/π-b/π)*(π*|r-1/2|)) =
      (PathClock.wave (-(a-b)/2)*PathClock.wave ((a-b)*r)).re :=
    fun a b r => by simpa only [sub_zero] using Clock.rotate a b 0 r
  simp only [Dates.zero,Clock.folded,levels,scale]
  exact q

end
end ModularTime.Physical
