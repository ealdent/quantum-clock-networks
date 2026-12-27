import Frontiers.path_capacity.extensions.BuresAngle
import Frontiers.path_capacity.extensions.SphereArc

/-! Isometric segments of density matrices, in the original dimension.
The projection out of the purification space cannot increase distances.
The distance between the endpoints forces equality on every subarc. -/
namespace PathMoments
open Matrix SignalInfo SignalRead Real
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]
variable [Nonempty E] {A B : CMat E}

omit [Nonempty E] in
theorem same_end (a : A.PosSemidef) (b : B.PosSemidef)
    (s : A.trace = 1) (t : B.trace = 1) (h : turn A B = 0) : A = B := by
  obtain ⟨y,u,e,k⟩ := realize_angle a b s t
  have m := ket_unit (CFC.sqrt A) (by rw [square a,s])
  have v := PathSphere.unit_eq m u (k.trans h)
  rw [← e,← v]
  exact (square a).symm

omit [Nonempty E] in
theorem turn_self (a : A.PosSemidef) (s : A.trace = 1) : turn A A = 0 := by
  have e := CFC.sqrt_mul_sqrt_self A a.nonneg
  rw [turn,root,e,nuclear,a.isHermitian.eq,CFC.sqrt_unique rfl a.nonneg,s,
    Complex.one_re,arccos_one]

theorem segment (a : A.PosSemidef) (b : B.PosSemidef)
    (s : A.trace = 1) (t : B.trace = 1) :
    ∃ g : ℝ → CMat E, Continuous g ∧ (∀ x, (g x).PosSemidef) ∧ (∀ x, (g x).trace = 1) ∧
      g 0 = A ∧ g (turn A B) = B ∧
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ turn A B → turn (g u) (g v) = v-u := by
  obtain ⟨y,hy,e,k⟩ := realize_angle a b s t
  have hx := ket_unit (CFC.sqrt A) (by rw [square a,s])
  have r : turn A B ≤ π/2 := arccos_le_pi_div_two.mpr (root_ge _ _)
  obtain ⟨f,c,j,l,m,i⟩ := PathSphere.interpolate hx hy (k.trans_le r)
  rw [k] at m i
  let g := out ∘ f
  have p (u : ℝ) : (g u).PosSemidef := out_pos _
  have q (u : ℝ) : (g u).trace = 1 := out_trace (j u)
  have z : g 0 = A := by
    rw [show g 0 = out (f 0) from rfl,l]
    exact square a
  have w : g (turn A B) = B := by rw [show g _ = out (f (turn A B)) from rfl,m,e]
  have dist (u v : ℝ) (a : 0 ≤ u) (b : u ≤ v) (d : v ≤ turn A B) :
      turn (g u) (g v) ≤ v-u := (projected_angle (j u) (j v)).trans_eq (i u v a b d)
  refine ⟨g,out_cont.comp c,p,q,z,w,fun u v lo mid hi => (dist u v lo mid hi).antisymm ?_⟩
  have d := dist 0 u le_rfl lo (mid.trans hi)
  have h := dist v (turn A B) (lo.trans mid) hi le_rfl
  rw [z] at d
  rw [w] at h
  linarith [turn_triangle a (p u) b s (q u) t,turn_triangle (p u) (p v) b (q u) (q v) t]

end
end PathMoments
