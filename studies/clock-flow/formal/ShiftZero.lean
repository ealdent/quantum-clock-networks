import ClockFlow.ShiftMirror

/-! An exact constraint fixes the total energy only on occupied
rows. These rows suffice for the controlled equivalence theorem. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U V A B R : Operator I} {i j : I} {e : D → I → ℂ} {u v p : I → ℂ}
variable {s : I → ℝ} {r : J → ℝ} {W : Operator (I × J)} {t : ℝ}

theorem zero_total (s : I → ℝ) (r : J → ℝ) (W : Operator (I × J))
    (z : charges (total s r) ()*W=0) (j : I × J) (q : W j j≠0) :
    s j.1+r j.2=0 := by
  have a := congrArg (fun T : Operator (I × J) => T j j) z
  simp only [charges,diagonal_mul,total,zero_apply] at a
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp a).resolve_right q)

theorem zero_mirror (n : 0 ≤ W) (w : W ∈ symmetries (charges (total s r)))
    (z : charges (total s r) ()*W=0) (t : ℝ) :
    normalizedAny (charges (total s r)) W (diagonal (left s t)) (diagonal (right r (-t))) := by
  apply (same_even_controlled n w t).mpr
  intro j q
  rw [zero_total _ _ _ z j q]
  simp [phase]

theorem lone_clock (s : I → ℝ) (r : J → ℝ) (n : 0 ≤ W)
    (w : W ∈ symmetries (charges (total s r))) (q : ∀ i j, r i=r j) (t : ℝ) :
    normalizedSame (charges (total s r)) W (diagonal (left s t)) 1 := by
  apply (phase_test (u:=left s t) (fun _ => phase_length _ _) n w).mpr
  intro i j a _
  have z := (same_sum i j).mp a
  rw [q j.2 i.2,sub_self,sub_eq_zero] at z
  rw [left,left,z]

def ray (i : I) : Operator I := single i i 1

theorem ray_density (j : I) : GroundRelation.density (ray j) :=
  ⟨nonneg_iff_posSemidef.mp (marked j).nonneg,by simp [ray]⟩

theorem ray_here (e : D → I → ℂ) (j : I) : ray j ∈ symmetries (charges e) :=
  one_link (fun _ => rfl)

theorem ray_kept (j : I) (k : ∀ i, ‖u i‖=1) : channel (diagonal u) (ray j)=ray j := by
  apply (no_slot k).mpr
  intro a b n
  by_cases x : j=a
  · by_cases y : j=b
    · rw [← x,← y]
    simp [ray,y] at n
  simp [ray,x] at n

end ClockFlow.Shifts
