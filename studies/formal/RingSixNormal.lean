import Formal.RingSixSmall

/-!
The approximate annihilator of a three-dimensional span. Controlling
the error relative to d is essential. Merely setting d to zero would
lose the leading term of the last contraction.
-/
noncomputable section
namespace RingSix

structure Normal (T : Triple K) (d : K) (X : M K) : Prop where
  bound : MB X
  orth : ∀ i, pair X (T i) ≼ₛ d

variable {P X Y : M K} {A B C T : Triple K} {d : K}

theorem Normal.close (f : Free T) (t : Tiny d) (p : Normal T d P) (n : sm P ≠ 0) (q : Normal T d X) :
    ∃ c : K, Bdd c ∧ MS (X - c • P) d := by
  obtain ⟨i,j,u⟩ := p.bound.live n
  let c := X i j/P i j
  have b := (q.bound i j).div u
  refine ⟨c,b,MS.via_scale ?_⟩
  intro a r h
  have x (l) : pair (sm (a • (X - c • P))) (tops T l) = 0 := by
    rw [tops,← sh_pair r (f.finite l),pair_scale,pair_sub,pair_scale]
    exact ((below_refl a).mul ((q.orth l).sub ((p.orth l).left b))).tiny h |>.sh
  have y (l) : pair (sm P) (tops T l) = 0 := by
    rw [tops,← sh_pair p.bound (f.finite l)]
    exact ((p.orth l).tiny t).sh
  obtain ⟨k,z⟩ := common_line f.free y x n
  have m := congrFun (congrFun z i) j
  change k*sh (P i j) = sh (a*(X i j - X i j/P i j*P i j)) at m
  rw [div_mul_cancel₀ _ u.ne,sub_self,mul_zero,sh_zero] at m
  rw [← z,(mul_eq_zero.mp m).resolve_right u.sh,zero_smul]

/-- A nonzero normal can stand in for either factor in a bounded product. -/
theorem Normal.relay (f : Free T) (t : Tiny d) (p : Normal T d P) (n : sm P ≠ 0)
    (q : Normal T d X) (b : MB Y) (h : MS (mm Y P) d) : MS (mm Y X) d := by
  obtain ⟨c,a,l⟩ := p.close f t n q
  have e := l.left b
  rw [mm_sub_right,mm_scale_right] at e
  simpa only [sub_add_cancel] using e.plus (h.smul a)

theorem Normal.relay_left (f : Free T) (t : Tiny d) (p : Normal T d P) (n : sm P ≠ 0)
    (q : Normal T d X) (b : MB Y) (h : MS (mm P Y) d) : MS (mm X Y) d := by
  obtain ⟨c,a,l⟩ := p.close f t n q
  have e := l.right b
  rw [mm_sub_left,mm_scale_left] at e
  simpa only [sub_add_cancel] using e.plus (h.smul a)

/-- The determinant of P controls the product of two normals with
    any member of the tested triple inserted between them. -/
theorem Normal.sandwich (f : Free T) (t : Tiny d) (p : Normal T d P) (n : sm P ≠ 0)
    (u : det P ≼ₛ d) (q : Normal T d X) (r : Normal T d Y) (i : J) :
    MS (mm (mm X (T i)) Y) d := by
  apply p.relay f t n r (q.bound.mm (f.finite _))
  rw [mm_assoc]
  apply p.relay_left f t n q ((f.finite _).mm p.bound)
  rw [← mm_assoc]
  intro a b
  rw [insert]
  exact ((p.orth _).right (p.bound _ _)).sub (u.right ((f.finite _).adj _ _))

/-- Two independent input directions whose images are normals force
    the common right multiplier to have small determinant. -/
theorem normal_det (a : Free A) (b : Free B) (t : Tiny d)
    (q : ∀ i, Normal B d (mm (A i) X)) (x : MB X)
    (i : J) (n : sm (mm (A i) X) ≠ 0) : det X ≼ₛ d := by
  obtain ⟨j,hj⟩ : ∃ j : J, i ≠ j := by
    by_cases h : i = 0
    · exact ⟨1,by rw [h]; decide⟩
    exact ⟨0,h⟩
  obtain ⟨c,u,v⟩ := (q i).close b t n (q j)
  rw [← mm_scale_left,← mm_sub_left] at v
  have s : sm (A j - c • A i) ≠ 0 := by
    rw [sh_sm_sub (a.finite j) ((a.finite i).smul u),sh_sm_scale u (a.finite _),sub_ne_zero]
    exact (indep_diff a.free hj (sh c)).symm
  obtain ⟨k,l,z⟩ := ((a.finite j).sub ((a.finite i).smul u)).live s
  have h := v.right x.adj k l
  rw [adj_right] at h
  exact h.of_right z

/-- Normalized third labels. Relative to d all tested contractions
    involving such a label are small, including the triple 222. -/
structure Fade (d : K) (A B C : Triple K) : Prop where
  tiny : Tiny d
  a : Free A
  b : Free B
  c : Free C
  test : ∀ i j k, i = 2 ∨ j = 2 ∨ k = 2 → tri (A i) (B j) (C k) ≼ₛ d

namespace Fade
variable (p : Fade d A B C)
include p

theorem rot : Fade d B C A := by
  refine ⟨p.tiny,p.b,p.c,p.a,fun i j k h => ?_⟩
  rw [← cycle (A k)]
  exact p.test _ _ _ (by tauto)

theorem first (k) : Normal B d (mm (C k) (A 2)) := by
  refine ⟨(p.c.finite _).mm (p.a.finite _),fun j => ?_⟩
  change tri _ _ _ ≼ₛ _
  rw [cycle]
  exact p.test _ _ _ (.inl rfl)

theorem last (k) : Normal B d (mm (C 2) (A k)) := by
  refine ⟨(p.c.finite _).mm (p.a.finite _),fun j => ?_⟩
  change tri _ _ _ ≼ₛ _
  rw [cycle]
  exact p.test _ _ _ (.inr (.inr rfl))

theorem witness : ∃ k, sm (mm (C k) (A 2)) ≠ 0 :=
  p.c.some_left (p.a.finite _) (p.a.free.ne_zero 2)

theorem det_small : det (A 2) ≼ₛ d := by
  obtain ⟨k,n⟩ := p.witness
  exact normal_det p.c p.b p.tiny p.first (p.a.finite _) k n

theorem through (j) : MS (mm (mm (A 2) (B j)) (C 2)) d := by
  obtain ⟨k,n⟩ := p.witness
  have f : det (mm (C k) (A 2)) ≼ₛ d := by
    rw [det_mm]
    exact p.det_small.left (p.c.finite k).det
  apply p.c.remove_left
  intro l
  apply p.a.remove_right
  intro i
  have g := (p.first k).sandwich p.b p.tiny n f (p.first l) (p.last i) j
  simpa only [mm_assoc] using g

theorem product : MS (mm (A 2) (B 2)) d := by
  obtain ⟨k,n⟩ := p.rot.rot.witness
  apply p.c.remove_right
  intro i
  rw [mm_assoc]
  apply (p.rot.rot.first k).relay p.a p.tiny n (p.rot.rot.last i) (p.a.finite _)
  rw [← mm_assoc]
  exact p.through k

theorem cubic :
    tri (A 2) (B 2) (C 2) * tri (A 2) (B 2) (C 2) ≼ₛ d*d*d := by
  let X := mm (mm (A 2) (B 2)) (C 2)
  have dx : det X ≼ₛ d*d*d := by
    unfold X
    rw [det_mm,det_mm]
    exact (p.det_small.mul p.rot.det_small).mul p.rot.rot.det_small
  have sq : MS (mm X X) (d*d*d) := by
    have q := (p.product.mul p.rot.rot.product).mul p.rot.product
    simpa only [X,mm_assoc] using q
  change tr X * tr X ≼ₛ _
  rw [trace_square]
  exact sq.trace.add (dx.add dx)

theorem impossible (n : d ≠ 0) (q : tri (A 2) (B 2) (C 2) ≍ₛ d) : False :=
  (((q.mul q).high.trans p.cubic).unit_or (mul_ne_zero n n) p.tiny.bdd).not_tiny p.tiny

end Fade

end RingSix
