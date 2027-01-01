import ClockFlow.PatternOrder

/-! The same unchanging system supports a static, full-support law
whose only compatible one-at-a-time permutation is any one specified in advance. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order Cube
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J D : Type*} [Fintype J] [DecidableEq J]
  {A B U : Finset J} {i : J} {C : Finset J → Prop}
  {x y : Bits J} {a : ℝ}
variable [Fintype I] [DecidableEq I] {w : Bits J → Bits J → ℝ}
  {E : D → Operator I}
variable {n : ℕ} {π ρ : J ≃ Fin n}

omit [DecidableEq J] in
theorem unique_scan (h : 0<n) :
    (scan ρ h).valid (down π) ↔ ρ=π := by
  constructor
  · intro c
    have mono {i j : J} (t : π i≤π j) : ρ i≤ρ j := by
      have b := c ((ρ j).val+1) (ρ j).isLt j
        ((mem_initial _ _ _).mpr (Nat.lt_succ_self _)) i t
      exact Nat.le_of_lt_succ ((mem_initial ρ _ _).mp b)
    have m : StrictMono (fun k => ρ (π.symm k)) := by
      intro i j r
      exact lt_of_le_of_ne (mono (by simpa using r.le))
        (fun e => r.ne (π.symm.injective (ρ.injective e)))
    apply Equiv.ext
    intro i
    have y : ρ (π.symm (π i))=π i := le_antisymm m.apply_le m.le_apply
    simpa using y
  rintro rfl
  exact scan_valid _ _

theorem unique_order [Nonempty I] (π : J ≃ Fin n) (h : 0<n)
    {e : ℝ} (z : 0<e) (t : ∀ i, (E i).IsHermitian) :
    ∃ w : Bits J → Bits J → ℝ, balanced w ∧ (∀ x y, |size J * w x y-1|<e) ∧
      (∀ x y R, channel (idle I w x y) R=w x y • R) ∧
      ∀ ρ : J ≃ Fin n, feasible ((scan ρ h).plan false false) E (idle I w) ↔ ρ=π := by
  obtain ⟨f,b,r,g,_⟩ := idle_schedules (down_family π) z t
  exact ⟨f,b,r,idle_channel b,fun ρ => (g _ _).trans (unique_scan h)⟩

end ClockFlow.Schedule
