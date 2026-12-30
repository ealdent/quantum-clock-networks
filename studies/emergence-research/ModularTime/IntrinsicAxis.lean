import ModularTime.Transporters

namespace ModularTime.Epoch
open Set
noncomputable section

open Filter Topology Function Equiv
variable {L X : Type*} [TopologicalSpace L] [MetricSpace X]
  {π : L → X} {G : Subgroup (Perm L)} {a b : Perm L}

variable [ConditionallyCompleteLinearOrder L] [OrderTopology L] [DenselyOrdered L]
  (c : Cover π G)
include c

/-- Put an additive coordinate on the ordered cover, selecting only
the origin. Positive scale is free. -/
theorem Cover.coordinate [Nontrivial L] (o : L) :
    ∃ e : ℝ ≃o L, e 0 = o ∧ ∀ t, ∃ a ∈ G, StrictMono (a : L → L) ∧
      ∀ s, a (e s) = e (t+s) := by
  choose w m inc base using c.go o
  have one : w o = 1 :=
    c.unique (m o) G.one_mem (inc o) (strictMono_id) (x := o) (base o)
  have combine (x y : L) : w (w x y) = w x * w y :=
    c.unique (m _) (G.mul_mem (m x) (m y)) (inc _) ((inc x).comp (inc y))
      (x := o) (by rw [Perm.mul_apply,base,base])
  have flip (x : L) : w ((w x)⁻¹ o) = (w x)⁻¹ :=
    c.unique (m _) (G.inv_mem (m x)) (inc _) (plus_inv (inc x))
      (x := o) (base _)
  letI : Zero L := ⟨o⟩
  letI : Add L := ⟨fun x y => w x y⟩
  letI : Neg L := ⟨fun x => (w x)⁻¹ o⟩
  letI : AddGroup L :=
    { add_assoc := fun x y z => by
        change w (w x y) z = w x (w y z)
        rw [combine,Perm.mul_apply]
      zero_add := fun x => by change w o x = x; rw [one,Perm.one_apply]
      add_zero := base
      neg_add_cancel := fun x => by change w ((w x)⁻¹ o) x = o;rw [flip]; exact (w x).symm_apply_eq.mpr (base x).symm
      nsmul := nsmulRec
      zsmul := zsmulRec }
  letI : AddLeftStrictMono L := ⟨fun x _ _ h => inc x h⟩
  letI : AddRightStrictMono L := ⟨fun x y z h => c.compare (m y) (m z) (inc y) (inc z)
    (x := o) (by rwa [base,base]) x⟩
  obtain ⟨f,k⟩ := real_order L
  have z : f o = 0 := by
    have l := k o o
    rw [show o+o = o from base o] at l
    linarith
  refine ⟨f.symm,f.symm_apply_eq.mpr z.symm,fun t => ⟨w (f.symm t),m _,inc _,?_⟩⟩
  intro s
  apply f.injective
  change f (f.symm t + f.symm s) = _
  rw [k,f.apply_symm_apply,f.apply_symm_apply,f.apply_symm_apply]
end
end ModularTime.Epoch
