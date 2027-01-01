import WideAction

/-! # Compatibility across bilocal function spaces

If two intermediate polynomials are the same function on the configuration
space then their regular Hessian and second action agree, even if the
inner displacements and the inner kinetic kernels differ.
-/
noncomputable section
namespace Wheeler.Region
open TorusSpace Poly
variable {J : Type} [Fintype J] [DecidableEq J] (B : Region J)
  (k m l : B.Kernel) (e f : Point) (z : B.Config) (U : B.Form)
  {F G : Poly (Wide B.Form)}
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 780000

theorem overlap_grad (he : ∀ q, (B.wide k e).val q F = (B.wide m f).val q G) :
    (B.wide k e).grad z F = (B.wide m f).grad z G := by
  apply (B.wide k e).separate
  intro v
  have h := (B.wide k e).first z v F
  simp_rw [he] at h
  exact h.unique ((B.wide m f).first z v G)

theorem overlap_second (he : ∀ q, (B.wide k e).val q F = (B.wide m f).val q G) :
    (B.wide k e).secondMap z F = (B.wide m f).secondMap z G := by
  apply LinearMap.ext
  intro v
  apply (B.wide k e).separate
  intro w
  have h := (B.wide k e).second z v w F
  simp_rw [B.overlap_grad k m e f _ he] at h
  exact h.unique ((B.wide m f).second z v w G)

theorem overlap_row (he : ∀ q, (B.wide k e).val q F = (B.wide m f).val q G) :
    B.wideRow k e z F = B.wideRow m f z G := by
  have d := B.overlap_second k m e f z he
  unfold Calculus.secondMap at d
  have alg (u v w t : Module.End ℝ (Fields J)) (h : u + v = w + t) : w - u = v - t := by
    calc
      w - u = (w + t) - (u + t) := by abel
      _ = v - t := by rw [← h]; abel
  have a := alg _ _ _ _ d
  apply sub_eq_zero.mp
  apply GraphContact.union_zero (B.wide_contact m f z G) (B.wide_contact k e z F)
  rw [a]
  intro x i v
  simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply, wideRow_action]

theorem overlap_H (he : ∀ q, (B.wide k e).val q F = (B.wide m f).val q G) (d : Point) :
    B.outerH k l z U F (e,d) = B.outerH m l z U G (f,d) := by
  have eq : B.outerKin k l z F (e,d) = B.outerKin m l z G (f,d) := by
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg avg
    apply eval_ext
    intro x
    simp only [outer_eval, B.overlap_row k m e f z he]
  simp only [outerH, eq, he]

theorem secondSplit_overlap (d : Point) (ψ : Domain.Wave (B.wide k e).value)
    (χ : Domain.Wave (B.wide m f).value) (he : ψ.val = χ.val) :
    B.secondSplit k l z U e d ψ = B.secondSplit m l z U f d χ := by
  obtain ⟨P,Q,rfl⟩ := Domain.cases _ ψ
  obtain ⟨F,G,rfl⟩ := Domain.cases _ χ
  change Domain.amp (B.wide k e).value P Q = Domain.amp (B.wide m f).value F G at he
  have r (q) : (B.wide k e).val q P = (B.wide m f).val q F := by
    simpa [Calculus.val, Domain.amp] using congrArg Complex.re (congrFun he q)
  have i (q) : (B.wide k e).val q Q = (B.wide m f).val q G := by
    simpa [Calculus.val, Domain.amp] using congrArg Complex.im (congrFun he q)
  rw [secondSplit_wave, secondSplit_wave, B.overlap_H k m l e f z U r d,
    B.overlap_H k m l e f z U i d]

#print axioms overlap_row
#print axioms secondSplit_overlap
end Wheeler.Region
