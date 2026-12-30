import ModularTime.BackCenter

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {f g : Table} {m n : ℕ}

def Recovered (f g : Table) (n : ℕ) :=
  (Agree f g n ∧ RealThrough f n) ∨ (2≤n ∧ Pivot f n ∧ ∃ d, Agree f (orient d g) n)

theorem first_complex (a : Regular f m) (af : Fixed f) (b : Varies g m)
    (bp : WeightedAnalytic g m) (e : Readings f g m) (nz : Nonzero f)
    (prev : Agree f g n) (real : RealThrough f n) (later : ¬ RealThrough f (n+1))
    (le : n+1 ≤ m) : ∃ d, Agree f (orient d g) (n+1) := by
  have ch : Choice f g (n+1) := by
    intro w hw
    have re := begin_real a b e nz prev real le w hw
    exact ⟨re,im_sq (e.yes w (hw.le.trans le)) re⟩
  unfold RealThrough at later
  push Not at later
  obtain ⟨w,hlo,hn⟩ := later
  have hw : w.length=n+1 := by
    by_contra h
    exact hn (real w (by omega))
  obtain ⟨u,v,c,hu,hv,hc,hl,nw,ne⟩ :=
    center a nz ((n+1)/2) (by omega) (by omega) le w hw hn
  obtain ⟨d,hd⟩ := ch.pick hl
  exact ⟨d,same_depth a af (b.aimed d) (bp.aimed d) (prev.aimed real d) (ch.aimed d)
    le u v c hu hv hc hl nw ne hd⟩

theorem step (a : Regular f m) (af : Fixed f) (b : Varies g m)
    (bp : WeightedAnalytic g m) (e : Readings f g m) (nz : Nonzero f)
    (fa : Flip f) (fb : Flip g) (dup : Copies f)
    (prev : Recovered f g n) (le : n+1 ≤ m) (lo : 1≤n) :
    Recovered f g (n+1) := by
  rcases prev with ⟨h,r⟩|⟨l,p,d,h⟩
  · by_cases real : RealThrough f (n+1)
    · exact .inl ⟨more_real a b e nz h real le,real⟩
    · exact .inr ⟨by omega,first_pivot a nz r real le,first_complex a af b bp e nz h r real le⟩
  · obtain ⟨next,c⟩ := p.pad dup l
    exact .inr ⟨by omega,next,d,later a (b.aimed d) fa (fb.aimed d) (e.aimed d) h c le⟩

theorem recover (a : Regular f m) (af : Fixed f) (b : Varies g m)
    (bp : WeightedAnalytic g m) (e : Readings f g m) (nz : Nonzero f)
    (fa : Flip f) (fb : Flip g) (dup : Copies f)
    (start : Agree f g 1) (real : RealThrough f 1) : ∃ d, Agree f (orient d g) m := by
  have all (k : ℕ) (le : k≤m) (lo : 1≤k) : Recovered f g k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases l : 1≤k
      · exact step a af b bp e nz fa fb dup (ih (by omega) l) le l
      · have : k=0 := by omega
        subst k
        exact .inl ⟨start,real⟩
  by_cases l : 1≤m
  · rcases all m le_rfl l with ⟨h,_⟩|⟨_,_,d,h⟩
    · exact ⟨false,h⟩
    · exact ⟨d,h⟩
  · exact ⟨false,fun w hw => start w (by omega)⟩

end ModularTime.ReturnTest

