import ModularTime.Sheets

namespace ModularTime.Epoch
open Set
noncomputable section

variable {G : Type*} [AddGroup G] [ConditionallyCompleteLinearOrder G]
  [AddLeftStrictMono G] [AddRightStrictMono G]

local instance weak_left : AddLeftMono G :=
  ⟨fun a _ _ h => (show StrictMono (a+·) from fun _ _ k => add_lt_add_left k a).monotone h⟩

local instance weak_right : AddRightMono G :=
  ⟨fun a _ _ h => (show StrictMono (·+a) from fun _ _ k => add_lt_add_right k a).monotone h⟩

theorem unbounded {a : G} (p : 0 < a) (b : G) : ∃ n : ℕ, b < n • a := by
  by_contra! h
  let S := Set.range fun n : ℕ => n • a
  have bound : BddAbove S := ⟨b,by rintro _ ⟨n,rfl⟩; exact h n⟩
  have m : sSup S ≤ sSup S - a := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨n,rfl⟩
    rw [le_sub_iff_add_le,← succ_nsmul]
    exact le_csSup bound (mem_range_self _)
  exact (sub_lt_self _ p).not_ge m

theorem bracket {a : G} (p : 0 < a) (b : G) :
    ∃ n : ℤ, n • a ≤ b ∧ b < (n+1) • a := by
  have v : StrictMono (fun n : ℤ => n • a) := by
    apply strictMono_int_of_lt_succ
    intro n
    rw [add_zsmul,one_zsmul]
    exact lt_add_of_pos_right _ p
  obtain ⟨k,h⟩ := unbounded p b
  obtain ⟨m,l⟩ := unbounded p (-b)
  have high : b < (k:ℤ) • a := by rwa [natCast_zsmul]
  have low : (-(m:ℤ)) • a < b := by rwa [neg_zsmul,natCast_zsmul,neg_lt]
  obtain ⟨n,y,h⟩ := Int.exists_greatest_of_bdd (P := fun n : ℤ => n • a ≤ b)
    ⟨(k:ℤ),fun _ g => (v.lt_iff_lt.mp (g.trans_lt high)).le⟩ ⟨_,low.le⟩
  exact ⟨n,y,lt_of_not_ge fun o => (lt_add_one n).not_ge (h _ o)⟩

variable [DenselyOrdered G]

theorem half_step {a : G} (h : 0 < a) : ∃ b : G, 0 < b ∧ b+b < a := by
  obtain ⟨x,v,w⟩ := exists_between h
  have m : 0 < -x+a := lt_neg_add_iff_add_lt.mpr (by rwa [add_zero])
  obtain ⟨b,p,r⟩ := exists_between (lt_min v m)
  exact ⟨b,p,(add_lt_add_right (r.trans_le (min_le_left _ _)) _).trans
    (lt_neg_add_iff_add_lt.mp (r.trans_le (min_le_right _ _)))⟩

/-- A complete dense order forces the two-sided ordered translation
group to be abelian. The group operation so far can be noncommutative. -/
theorem commute (x y : G) : x+y = y+x := by
  suffices h : ∀ a b : G, a+b ≤ b+a from le_antisymm (h x y) (h y x)
  intro a b
  by_contra! u
  obtain ⟨c,l,r⟩ := half_step (show 0 < -(b+a)+(a+b) from
    lt_neg_add_iff_add_lt.mpr (by rwa [add_zero]))
  obtain ⟨m,g,w⟩ := bracket l a
  obtain ⟨n,q,z⟩ := bracket l b
  have h : a+b < (b+a)+(c+c) := by
    calc
      _ < (m+1) • c + (n+1) • c := add_lt_add w z
      _ = (n • c + m • c) + (c+c) := by
        rw [← add_zsmul,show m+1+(n+1) = n+m+(1+1) by ring,
          add_zsmul,add_zsmul,add_zsmul,one_zsmul]
      _ ≤ _ := add_le_add_right (add_le_add q g) _
  exact h.asymm (lt_neg_add_iff_add_lt.mp r)
end
end ModularTime.Epoch
