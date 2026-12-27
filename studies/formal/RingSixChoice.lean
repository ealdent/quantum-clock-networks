import Formal.RingSixRates

/-!
Recover the possible site choice from the original unscaled measurements.
The witness is the value at one actual entry, so dominance by that entry
can be carried back to other row choices.
-/
noncomputable section
namespace RingSix

structure Pattern (e : K) (A B C : Triple K) : Prop where
  small : Tiny e
  nz : e ≠ 0
  u : ∀ i, MB (A i)
  v : ∀ i, MB (B i)
  w : ∀ i, MB (C i)
  peaks : High A B C
  tests : ∀ i j k, ¬exceptions i j k → tri (A i) (B j) (C k) ≍ₛ e

variable {A B C : Triple K} {a b c d e : K}

theorem Scaled.undo (h : Scaled A a) (i) : a • resize a A i = wt a i • A i := by
  by_cases m : i = 2
  · simp [resize,wt,m,smul_smul,h.ne]
  simp [resize,wt,m]

theorem tri_all {k : Type*} [Field k] (x y z : k) (X Y Z : M k) :
    tri (x • X) (y • Y) (z • Z) = x*y*z*tri X Y Z := by
  rw [tri_scale,cycle,tri_scale,cycle,tri_scale,cycle]
  ring

theorem resize_back (p : Scaled A a) (q : Scaled B b) (r : Scaled C c) (i j k) :
    tri (resize a A i) (resize b B j) (resize c C k)*(a*b*c) =
      wt a i*wt b j*wt c k*tri (A i) (B j) (C k) := by
  rw [mul_comm,← tri_all,p.undo,q.undo,r.undo,tri_all]

namespace Pattern
variable (h : Pattern e A B C)
include h

theorem rot : Pattern e B C A := by
  refine ⟨h.small,h.nz,h.v,h.w,h.u,h.peaks.rot,fun i j k n => ?_⟩
  rw [← cycle]
  apply h.tests
  rintro ⟨rfl,rfl,s⟩
  exact n ⟨rfl,rfl,s⟩

theorem mixed : A 2 ≠ 0 := by
  intro z
  apply (h.tests 2 2 2 (by simp [exceptions])).ne h.nz
  rw [z]
  simp [tri_pair,pair_eq]

theorem lift (p : Scaled A a) (q : Scaled B b) (r : Scaled C c) :
    ∃ d, Rates A B C a b c d ∧ d*(a*b*c) ≍ₛ e := by
  let d := tri (resize a A 2) (resize b B 2) (resize c C 2)
  have j : d*(a*b*c) ≍ₛ e := by
    unfold d
    rw [resize_back p q r]
    simpa [wt] using h.tests 2 2 2 (by simp [exceptions])
  refine ⟨d,⟨h.peaks,p,q,r,(p.up _).tri (q.up _) (r.up _),left_ne_zero_of_mul
    (j.ne h.nz),by rw [mul_comm]; exact j.tiny h.small,?_⟩,j⟩
  intro i l k n
  apply Same.cancel _ (mul_ne_zero (mul_ne_zero p.ne q.ne) r.ne)
  rw [resize_back p q r,mul_assoc _ d]
  exact (same_refl _).mul ((h.tests i l k n).trans j.symm)

theorem choose : MS (A 2) e ∨ MS (B 2) e ∨ MS (C 2) e := by
  obtain ⟨a,p⟩ := choose_scale h.u h.mixed
  obtain ⟨b,q⟩ := choose_scale h.v h.rot.mixed
  obtain ⟨c,r⟩ := choose_scale h.w h.rot.rot.mixed
  obtain ⟨d,t,j⟩ := h.lift p q r
  rcases p.size.cases with z|s
  · obtain ⟨x,y⟩ := t.unique z
    have v : d*(a*b*c) ≍ₛ a := (((same_refl a).right x).right y).left t.strong
    exact .inl (fun i k => (p.bound i k).trans (v.symm.trans j).low)
  rcases q.size.cases with z|u
  · have y := (t.rot.unique z).1
    have v : d*(a*b*c) ≍ₛ b := (((same_refl b).left s).right y).left t.strong
    exact .inr (.inl (fun i k => (q.bound i k).trans (v.symm.trans j).low))
  have v : d*(a*b*c) ≍ₛ c := ((same_refl c).left (s.mul u)).left t.strong
  exact .inr (.inr (fun i k => (r.bound i k).trans (v.symm.trans j).low))

theorem pins (i : J) (n : i ≠ 2) : Pin (tops A i) (tops B) (tops C) i := by
  constructor
  · rw [tops,tops,tops,← sh_tri (h.u _) (h.v _) (h.w _)]
    rcases casesJ i with rfl|rfl|rfl
    · exact h.peaks.zero.sh
    · exact h.peaks.one.sh
    · contradiction
  intro j k f
  rw [tops,tops,tops,← sh_tri (h.u _) (h.v _) (h.w _)]
  apply Tiny.sh
  exact (h.tests _ _ _ (by rintro ⟨rfl,rfl,_⟩; tauto)).tiny h.small

theorem scaled (p : MS (A 2) e) : MB (e⁻¹ • A 2) ∧
    tri (sm (e⁻¹ • A 2)) (tops B 2) (tops C 2) ≠ 0 := by
  have m : MB (e⁻¹ • A 2) := fun i j => by
    change Bdd (e⁻¹*A 2 i j)
    rw [← div_eq_inv_mul]
    exact (p _ _).div
  refine ⟨m,?_⟩
  rw [tops,tops,← sh_tri m (h.v _) (h.w _),tri_scale,← div_eq_inv_mul]
  exact ((h.tests 2 2 2 (by simp [exceptions])).div h.nz).sh

theorem ind (u : tops A 2 ≠ 0) : LinearIndependent ℂ (tops A) := by
  have p := h.pins 0 (by decide)
  have q := h.pins 1 (by decide)
  refine independent3 p.hit q.hit (q.miss _ _ (by decide)) (p.miss _ _ (by decide)) u (.inl ⟨?_,?_⟩)
  · rw [cycle]
    exact (h.rot.pins 0 (by decide)).miss 0 2 (by decide)
  · rw [cycle]
    exact (h.rot.pins 1 (by decide)).miss 1 2 (by decide)

end Pattern
end RingSix
