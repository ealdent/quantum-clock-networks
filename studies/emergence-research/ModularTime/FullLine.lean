import ModularTime.OrderedPowers
import Mathlib.Data.Real.Embedding

namespace ModularTime.Epoch
open Set
noncomputable section

/-- No order-complete dense proper subgroup of the line. -/
theorem onto {G : Type*} [ConditionallyCompleteLinearOrder G]
    {f : G → ℝ} (p : StrictMono f) (d : Dense (range f)) :
    Function.Surjective f := by
  intro t
  let S := {x | f x < t}
  obtain ⟨_,⟨a,rfl⟩,_,l⟩ := d.exists_between (show t-1 < t by linarith)
  obtain ⟨_,⟨b,rfl⟩,r,_⟩ := d.exists_between (show t < t+1 by linarith)
  have k : BddAbove S :=
    ⟨b,fun y hy => (p.lt_iff_lt.mp ((show f y < t from hy).trans r)).le⟩
  have e : S.Nonempty := ⟨a,l⟩
  refine ⟨sSup S,le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)⟩
  · obtain ⟨_,⟨c,rfl⟩,g,v⟩ := d.exists_between h
    exact (p.lt_iff_lt.mp v).not_ge (csSup_le e fun y hy =>
      (p.lt_iff_lt.mp ((show f y < t from hy).trans g)).le)
  obtain ⟨_,⟨c,rfl⟩,g,v⟩ := d.exists_between h
  exact (p.lt_iff_lt.mp g).not_ge (le_csSup k (show c ∈ S from v))

theorem dense_image {G : Type*} [AddCommGroup G] [LinearOrder G] [DenselyOrdered G]
    [Nontrivial G] (f : G →+o ℝ) (p : StrictMono f) : Dense (range f) := by
  let S : AddSubgroup ℝ := f.toAddMonoidHom.range
  have n : S ≠ ⊥ := by
    intro k
    obtain ⟨x,v⟩ := exists_ne (0 : G)
    have h : f x ∈ S := ⟨x,rfl⟩
    rw [k] at h
    exact v (p.injective (show f x = f 0 by rw [map_zero];exact h))
  change Dense (S : Set ℝ)
  apply S.dense_of_no_min n
  rintro ⟨_,⟨⟨x,rfl⟩,g⟩,least⟩
  change 0 < f x at g
  have h := p.lt_iff_lt.mp (show f 0 < f x by rwa [map_zero])
  obtain ⟨y,l,r⟩ := exists_between h
  exact (p r).not_ge (least (show f y ∈ {u | u ∈ S ∧ 0 < u} from
    ⟨⟨y,rfl⟩,by simpa only [map_zero] using p l⟩))

/-- Dedekind completeness, order density and two-sided invariance
give an additive real coordinate even without assuming commutativity. -/
theorem real_order (G : Type*) [AddGroup G] [ConditionallyCompleteLinearOrder G]
    [AddLeftStrictMono G] [AddRightStrictMono G] [DenselyOrdered G] [Nontrivial G] :
    ∃ f : G ≃o ℝ, ∀ x y, f (x+y) = f x + f y := by
  letI : AddCommGroup G := { (inferInstance : AddGroup G) with add_comm := commute }
  letI : IsOrderedAddMonoid G :=
    { add_le_add_left := fun _ _ h a =>
        (show StrictMono (a+·) from fun _ _ k => add_lt_add_left k a).monotone h }
  letI : Archimedean G := ⟨fun x _ p =>
    let ⟨n,l⟩ := unbounded p x
    ⟨n,l.le⟩⟩
  obtain ⟨f,j⟩ := Archimedean.exists_orderAddMonoidHom_real_injective G
  have m : StrictMono f := (OrderHomClass.mono f).strictMono_of_injective j
  exact ⟨m.orderIsoOfSurjective f (onto m (dense_image f m)),map_add f⟩
end
end ModularTime.Epoch
