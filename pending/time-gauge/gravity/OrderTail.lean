import OrderGrade

/-! # A leading component and a strictly smaller remainder -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

variable {n k l : ℤ} {p q : Wave}

theorem Grade.scale (h : Grade n p) (b : ℂ) : Grade n (b • p) := by
  induction h with
  | zero => rw [smul_zero]; exact zero
  | term h => exact term ⟨h.1.scale b,h.2.scale b⟩
  | add _ _ u v => rw [smul_add]; exact u.add v

theorem Grade.sub (h : Grade n p) (k : Grade n q) : Grade n (p-q) := by
  rw [show p - q = p + (-1:ℂ) • q by module]
  exact h.add (k.scale (-1))

theorem Grade.scalar (h : Grade n p) : p ∈ scalarPoly := by
  induction h with
  | zero => exact scalarPoly.zero_mem
  | @term l p h =>
    change Spectrum 1 _ (fun s => forget (rho s p))
    simp only [h.2 _,map_smul]
    exact Spectrum.term _ (j := l) trivial
  | add _ _ u v => exact scalarPoly.add_mem u v

theorem Tail.scale (h : Tail n p) (b : ℂ) : Tail n (b • p) := by
  induction h with
  | zero => rw [smul_zero]; exact zero
  | term d g => exact term d (g.scale b)
  | add _ _ u v => rw [smul_add]; exact u.add v

theorem Tail.sub (h : Tail n p) (k : Tail n q) : Tail n (p-q) := by
  rw [show p - q = p + (-1:ℂ) • q by module]
  exact h.add (k.scale (-1))

theorem Tail.weaken (h : Tail n p) (e : k ≤ n) : Tail k p := by
  induction h with
  | zero => exact zero
  | term d g => exact term (e.trans d) g
  | add _ _ u v => exact u.add v

theorem Tail.split (h : Tail n p) : ∃ v, Grade n v ∧ Tail (n+1) (p-v) := by
  induction h with
  | zero => exact ⟨0,Grade.zero,by rw [sub_zero]; exact Tail.zero⟩
  | @term k p d g =>
    rcases d.eq_or_lt with rfl|h'
    · exact ⟨p,g,by rw [sub_self]; exact Tail.zero⟩
    · exact ⟨0,Grade.zero,by rw [sub_zero]; exact Tail.term (by omega : n+1 ≤ k) g⟩
  | @add p q _ _ u v =>
    obtain ⟨x,hx,h⟩ := u
    obtain ⟨y,hy,k⟩ := v
    exact ⟨_,hx.add hy,by rw [add_sub_add_comm]; exact h.add k⟩

#print axioms Grade.scalar
#print axioms Tail.sub
#print axioms Tail.weaken
#print axioms Tail.split
end Order

end ADM.Quantum.Response
