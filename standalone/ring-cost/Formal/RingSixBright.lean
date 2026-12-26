import Formal.RingSixTurn
import Formal.RingSixFan
import Formal.RingRows

/-!
Local alternatives for an exactly calibrated product row. Divide by
the isolated-site entries, which are nonzero because each label also
occurs on an ordinary word. A change means an amplitude unequal to
its continued background value, even when its modulus is unchanged.
-/
noncomputable section
namespace RingSix

def UniformExcept (F B : Table ℂ) : Prop :=
  (∀ i j h a b, ¬(j = i ∧ h = hh i ∧ a = i ∧ b = i) → F i j h a b = B i j h a b) ∧
  (∀ i, F i i (hh i) i i ≠ B i i (hh i) i i)

def Full (P : M ℂ) : Prop := ∀ i j, P i j ≠ 0
def product (P Q : M ℂ) : Table ℂ := fun _ _ h a b => P h.1 a * Q h.2 b

structure Exceptions (F : Table ℂ) (P Q : M ℂ) : Prop where
  l : Full P
  r : Full Q
  changed : UniformExcept F (product P Q)

variable {F : Table ℂ} {P Q : M ℂ}

namespace Exceptions
variable (p : Exceptions F P Q)
include p

theorem rest (i j h a b) (n : ¬(j = i ∧ h = hh i ∧ a = i ∧ b = i)) :
    F i j h a b = P h.1 a * Q h.2 b := p.changed.1 _ _ _ _ _ n

theorem same (i) : F i i (hh i) i i ≠ P i i*Q i i := p.changed.2 i

theorem diag (i) : det (F i i (hh i)) ≠ 0 := by
  rcases casesD i with rfl|rfl
  · rw [det,wedge,p.rest _ _ _ 0 1 (by decide),p.rest _ _ _ 1 0 (by decide),
      p.rest _ _ _ 1 1 (by decide)]
    convert mul_ne_zero (sub_ne_zero.mpr (p.same 0)) (mul_ne_zero (p.l 0 1) (p.r 0 1)) using 1
    simp only [hh]
    ring
  · rw [det,wedge,p.rest _ _ _ 0 1 (by decide),p.rest _ _ _ 1 0 (by decide),
      p.rest _ _ _ 0 0 (by decide)]
    convert mul_ne_zero (sub_ne_zero.mpr (p.same 1)) (mul_ne_zero (p.l 1 0) (p.r 1 0)) using 1
    simp only [hh]
    ring

theorem cross (i j) (d : i ≠ j) (h) : det (F i j h) = 0 := by
  have k (a b) := p.rest i j h a b (fun q => d q.1.symm)
  simp only [det,wedge,k]
  ring

theorem no_factor
    (d : det (F 0 0 (0,0)) * det (F 1 1 (1,1)) =
      det (F 0 1 (0,1))*det (F 1 0 (1,0))) : False := by
  rw [p.cross 0 1 (by decide),zero_mul] at d
  exact mul_ne_zero (p.diag 0) (p.diag 1) d

end Exceptions

theorem det_bil {k : Type*} [Field k] (L R A : M k) :
    det (fun i j => dot (L i) (act A (R j))) = det L * det A * det R := by
  rw [det,wedge,apply_det,mul_assoc]
  rfl

/-- At a changed slice the two exterior bases are invertible. -/
theorem fan_det {L R : D → M ℂ} {G : Hub ℂ} {W : D → D → V ℂ}
    (p : Exceptions (fan L R G W) P Q) (i : D) :
    det (L i) ≠ 0 ∧ det (R i) ≠ 0 := by
  have h := p.diag i
  unfold fan at h
  rw [det_bil] at h
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).1,(mul_ne_zero_iff.mp h).2⟩

/-- Equality of a row contribution at the mixed hub input removes
    the background in the equation at the first extreme input. -/
theorem Equation.first_row {L J R S X Y : M ℂ} {a b c : ℂ}
    (p : Exceptions F P Q) (d : Equation (F 0 0) (F 1 1) (F 0 1) L J R S X Y a b c)
    (j : D) : X 0 j = 0 := by
  let f (i : D) := Y i 0*P 0 0+Y i 1*P 0 1
  have eq (i : D) := d.identity mid i j
  have k (i l u v : D) := p.rest i l mid u v (fun z => mid_ne _ z.2.1)
  simp only [k] at eq
  simp only [mid] at eq
  have e : P 0 1*f 0 = P 0 0*f 1 := by
    apply mul_right_cancel₀ (p.r 1 j)
    unfold f
    linear_combination P 0 1 * eq 0 - P 0 0 * eq 1
  have z := d.identity (hh 0) 0 j
  have w := d.identity (hh 0) 1 j
  have r0 (i u) := p.rest 1 1 (hh 0) i u (fun z => hh_ne (by decide) z.2.1)
  have r1 (i u) := p.rest 0 1 (hh 0) i u (fun z => (by decide : (1:D) ≠ 0) z.1)
  simp only [r0,r1,p.rest 0 0 (hh 0) 0 1 (by decide),p.rest 0 0 (hh 0) 1 0 (by decide),
    p.rest 0 0 (hh 0) 1 1 (by decide)] at z w
  apply mul_left_cancel₀ (mul_ne_zero (p.l 0 1) (sub_ne_zero.mpr (p.same 0)))
  unfold f at e
  simp only [hh] at z w ⊢
  linear_combination P 0 1*z - P 0 0*w - Q 0 j*e

theorem Equation.last_column {L J R S X Y : M ℂ} {a b c : ℂ}
    (p : Exceptions F P Q) (d : Equation (F 0 0) (F 1 1) (F 0 1) L J R S X Y a b c)
    (i : D) : Y i 1 = 0 := by
  let f (j : D) := Q 1 0*X 0 j+Q 1 1*X 1 j
  have eq (j : D) := d.identity mid i j
  have k (a b u v : D) := p.rest a b mid u v (fun z => mid_ne _ z.2.1)
  simp only [k] at eq
  simp only [mid] at eq
  have e : Q 1 0*f 1 = Q 1 1*f 0 := by
    apply mul_right_cancel₀ (p.l 0 i)
    unfold f
    linear_combination Q 1 0 * eq 1 - Q 1 1 * eq 0
  have z := d.identity (hh 1) i 1
  have w := d.identity (hh 1) i 0
  have r0 (j u) := p.rest 0 0 (hh 1) j u (fun z => hh_ne (by decide) z.2.1)
  have r1 (j u) := p.rest 0 1 (hh 1) j u (fun z => (by decide : (1:D) ≠ 0) z.1)
  simp only [r0,r1,p.rest 1 1 (hh 1) 0 0 (by decide),p.rest 1 1 (hh 1) 0 1 (by decide),
    p.rest 1 1 (hh 1) 1 0 (by decide)] at z w
  apply mul_left_cancel₀ (mul_ne_zero (p.r 1 0) (sub_ne_zero.mpr (p.same 1)))
  unfold f at e
  simp only [hh] at z w ⊢
  linear_combination Q 1 0*z - Q 1 1*w - P 1 i*e

theorem no_single_row {U : M ℂ} (n : det U ≠ 0) (v w : V ℂ) (a : ℂ)
    (h : ∀ i j, w i*v j = a*U i j) : ∀ i, w i = 0 ∨ v = 0 := by
  have e : a*a*det U=0 := by
    rw [det,wedge]
    linear_combination -a*U 1 1*h 0 0 - w 0*v 0*h 1 1 + a*U 1 0*h 0 1 + w 0*v 1*h 1 0
  have z : a = 0 := or_self_iff.mp (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right n))
  intro i
  by_cases q : w i = 0
  · exact .inl q
  exact .inr (funext fun j => (mul_eq_zero.mp ((h i j).trans (by rw [z,zero_mul]))).resolve_left q)

theorem full_fan {L R : D → M ℂ} {G : Hub ℂ} {W : D → D → V ℂ}
    (p : Exceptions (fan L R G W) P Q) : False := by
  have k := fan_det p
  obtain ⟨X,Y,a,b,c,d⟩ := equation (A := fan L R G W 0 0) (B := fan L R G W 1 1)
    (C := fan L R G W 0 1) _ _ _ _ G (W 0 0) (W 1 1) (W 0 1)
    (k 0).1 (k 1).1 (k 0).2 (k 1).2 (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have r := d.first_row p
  have s := d.last_column p
  have t (A : M ℂ) (n : det A ≠ 0) (i : D) : A i ≠ 0 := by
    intro h
    rcases casesD i with rfl|rfl <;> simp [det,wedge,h] at n
  have xx (i j) : X i j = 0 := by
    rcases casesD i with rfl|rfl
    · exact r j
    exact (no_single_row (k 1).2 (R 0 1) (X 1) a
      (by simpa [r] using d.right) j).resolve_right (t _ (k 0).2 _)
  have yy (i j) : Y i j = 0 := by
    rcases casesD j with rfl|rfl
    · exact (no_single_row (k 0).1 (L 1 0) (fun i => Y i 0) b
        (by simpa [s] using d.left) i).resolve_right (t _ (k 1).1 _)
    exact s i
  rcases d.nonzero with ⟨i,j,q⟩|⟨i,j,q⟩|q
  · exact q (xx _ _)
  · exact q (yy _ _)
  have n := d.identity mid 0 0
  rw [p.rest 0 1 mid 0 0 (by decide),xx,xx,yy,yy] at n
  exact (mul_ne_zero q (mul_ne_zero (p.l 0 0) (p.r 1 0))) (by simpa [mid] using n.symm)

end RingSix
