import Formal.RingSixTriangle

/-!
Terminal constraints on the alternating triangle. A mixed label at A
allows all B and C labels. The mixed label at B ends in 1 and the
one at C starts in 1, so either possible order of the constant labels
gives a vanishing two-by-two determinant.
-/
noncomputable section
namespace RingSix
open RingObservation

def altLabels : J → H := ![hh 0,hh 1,(1,0)]

theorem in_order (x y z : H) (n : ¬equalEnds x y z) : ¬equalEnds y z x := by
  rintro ⟨i,rfl,rfl,rfl⟩
  exact n ⟨i,rfl,rfl,rfl⟩

structure FinalBand (A B C : Quad K) (h : K) : Prop where
  law : ∃ (P Q R : M K) (c : K), ∀ x y z, ¬equalEnds x y z →
    tri (A x) (B y) (C z) * band P Q R x y z = c ∧
      mag (h*tri (A x) (B y) (C z)) = mag c

variable {A B C : Quad K} {h : K}

theorem FinalBand.rot (p : FinalBand A B C h) : FinalBand B C A h := by
  obtain ⟨P,Q,R,c,k⟩ := p.law
  refine ⟨Q,R,P,c,fun x y z n => ?_⟩
  rw [← cycle,show band Q R P x y z = band P Q R z x y by unfold band; ring]
  exact k z x y (in_order _ _ _ (in_order _ _ _ n))

theorem none_mid (x y : H) : ¬equalEnds mid x y := by
  rintro ⟨i,e,_⟩
  exact mid_ne i e

theorem band_minor (P Q R : M K) (i j : J) (d : corners i j) :
    band P Q R mid (labels j) (altLabels i) * band P Q R mid (labels 2) (altLabels 2) =
    band P Q R mid (labels j) (altLabels 2) * band P Q R mid (labels 2) (altLabels i) := by
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [labels,altLabels,band,hh,mid] <;> ring

def response2 (A B C : Quad K) (h : K) (j i : J) :=
  h * tri (A mid) (B (labels j)) (C (altLabels i))

theorem FinalBand.same (p : FinalBand A B C h) (j i : J) :
    mag (response2 A B C h j i) = mag (response2 A B C h 2 2) := by
  obtain ⟨P,Q,R,c,k⟩ := p.law
  exact (k _ _ _ (none_mid _ _)).2.trans (k _ _ _ (none_mid _ _)).2.symm

theorem mag_zero {a : K} (e : mag a = 0) : a = 0 := by
  by_contra n
  exact mag_ne n e

theorem FinalBand.minor (p : FinalBand A B C h) (i j : J) (d : corners i j) :
    response2 A B C h j i * response2 A B C h 2 2 =
    response2 A B C h j 2 * response2 A B C h 2 i := by
  obtain ⟨P,Q,R,c,k⟩ := p.law
  by_cases z : c = 0
  · have w (a b) : response2 A B C h a b = 0 := by
      apply mag_zero
      rw [response2,(k _ _ _ (none_mid _ _)).2,z,mag,mul_zero]
    simp only [w,mul_zero]
  let g a b := band P Q R mid (labels a) (altLabels b)
  have e (a b) := (k _ (labels a) (altLabels b) (none_mid _ _)).1
  have n (a b) : g a b ≠ 0 := right_ne_zero_of_mul ((e a b).trans_ne z)
  have f (a b) : response2 A B C h a b * g a b = h*c := by rw [response2,mul_assoc]; exact congrArg (h * ·) (e a b)
  apply mul_right_cancel₀ (mul_ne_zero (n j i) (n 2 2))
  rw [mul_mul_mul_comm,f,f,show g j i*g 2 2=g j 2*g 2 i from band_minor P Q R i j d,
    mul_mul_mul_comm (response2 A B C h j 2),f,f]

variable {E S I : Type} [Fintype E] [DecidableEq E] [Fintype S] {B₀ : Basis E S I}

def twist (u : E → K) (e : Z ≃ E) (i : Z) (a : D) := if a = 1 then u (e i) else 1

omit [DecidableEq E] in
theorem phase_six (u : E → K) (e : Z ≃ E) (w : Word) :
    phased u (spell e w) = twist u e 0 (w 0) * twist u e 1 (w 1) * twist u e 2 (w 2) *
      twist u e 3 (w 3) * twist u e 4 (w 4) * twist u e 5 (w 5) := by
  simp only [phased,spell,Finset.prod_filter,six_prod e,Equiv.symm_apply_apply,twist]

theorem Chart.terminal (c : Chart B₀ triFaces triWire) {v : Local E I K}
    (p : RayRow (c.screen triCover) v) :
    FinalBand (triA (c.roll v)) (triB (c.roll v)) (triC (c.roll v)) (hold (c.roll v)) := by
  obtain ⟨u,a,_,m⟩ := p.desc
  let w := c.roll v
  let f := twist u c.edge
  let P i j := f 1 i*f 2 j * triP w i j
  let Q i j := f 3 i*f 4 j * triQ w i j
  let R i j := f 5 i*f 0 j * triR w i j
  refine ⟨P,Q,R,a,fun x y z n => ?_⟩
  obtain ⟨b,d⟩ := m _ (spell_ordinary c.edge (tri_mixed n))
  rw [phase_six,c.full,total_tri] at b
  rw [c.frozen,hold_tri,mul_comm] at d
  refine ⟨?_,d⟩
  change ringAmp w x y z * band P Q R x y z = a
  change f 0 x.1*f 1 x.2*f 2 y.1*f 3 y.2*f 4 z.1*f 5 z.2 *
    (ringAmp w x y z * band (triP w) (triQ w) (triR w) x y z) = a at b
  rw [← b]
  unfold band P Q R
  ring

end RingSix
