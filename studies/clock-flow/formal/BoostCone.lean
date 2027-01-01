import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The stabilizing translations have exactly two nonnegative
components. A closed additive set invariant under opposite scalings
cannot hide a negative component by making the other very large. -/
noncomputable section
namespace ClockFlow.Wedge
variable {u v x y r : ℝ}

structure Cone (C : ℝ → ℝ → Prop) : Prop where
  axes : ∀ x y, 0 ≤ x → 0 ≤ y → C x y
  add : ∀ x y u v, C x y → C u v → C (x+u) (y+v)
  scale : ∀ r x y, 0 < r → C x y → C (r*x) (y/r)
  closed₁ : IsClosed {y | C (-1) y}
  closed₂ : IsClosed {x | C x (-1)}
  strict₁ : ¬ C (-1) 0
  strict₂ : ¬ C 0 (-1)

variable {C : ℝ → ℝ → Prop}

theorem Cone.above (d : Cone C) (p : C u v) (a : u ≤ x) (b : v ≤ y) : C x y := by
  have t := d.add _ _ _ _ p (d.axes _ _ (sub_nonneg.mpr a) (sub_nonneg.mpr b))
  rwa [add_sub_cancel,add_sub_cancel] at t

theorem Cone.swap (d : Cone C) : Cone (fun x y => C y x) := by
  refine ⟨fun _ _ a b => d.axes _ _ b a,fun _ _ _ _ h g => d.add _ _ _ _ h g,
    ?_,d.closed₂,d.closed₁,d.strict₂,d.strict₁⟩
  intro r x y h p
  simpa [div_eq_mul_inv,mul_comm] using d.scale r⁻¹ y x (inv_pos.mpr h) p

theorem Cone.first (d : Cone C) (p : C x y) : 0 ≤ x := by
  by_contra! h
  apply d.strict₁
  have k : Set.Ioi 0 ⊆ {v | C (-1) v} := by
    intro v hv
    change 0 < v at hv
    let a := 1/(-x)
    let r := max a (y/v)
    have ha : 0 < a := one_div_pos.mpr (neg_pos.mpr h)
    have ar : a ≤ r := le_max_left _ _
    have hr := ha.trans_le ar
    apply d.above (d.scale r x y hr p)
    · have q := (div_le_iff₀ (by linarith : 0 < -x)).mp ar
      linarith
    · rw [div_le_iff₀ hr,mul_comm]
      exact (div_le_iff₀ hv).mp (le_max_right _ _)
  have t := closure_minimal k d.closed₁
  rw [closure_Ioi] at t
  exact t (Set.left_mem_Ici)

theorem Cone.exact (d : Cone C) : C x y ↔ 0 ≤ x ∧ 0 ≤ y :=
  ⟨fun p => ⟨d.first p,d.swap.first (x := y) (y := x) p⟩,fun p => d.axes _ _ p.1 p.2⟩

end ClockFlow.Wedge
