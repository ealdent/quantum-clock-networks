import OrderFamilyBlock

/-! # The filtration after specialization and compatibility with the constraints -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

inductive Small (S : Sector B) (n : ℤ) : E → Prop
  | discard {p : E} (hp : p ∈ S.null) : Small S n p
  | term {k : ℤ} {p : E} (d : n ≤ k) (h : Block S k p) : Small S n p
  | add {p q : E} (h : Small S n p) (e : Small S n q) : Small S n (p+q)

theorem Small.zero : Small S n 0 := discard S.null.zero_mem

theorem Small.mem (h : Small S n p) : p ∈ S.space := by
  induction h with
  | discard h => exact S.null_le h
  | term _ h => exact h.mem
  | add _ _ u v => exact S.space.add_mem u v

theorem Small.scale (h : Small S n p) (b : ℂ) : Small S n (b • p) := by
  induction h with
  | discard h => exact discard (S.null.smul_mem _ h)
  | term d h => exact term d (h.scale _)
  | add _ _ u v => rw [smul_add]; exact u.add v

theorem Small.sub (h : Small S n p) (k : Small S n q) : Small S n (p-q) := by
  rw [show p - q = p + (-1:ℂ) • q by module]
  exact h.add (k.scale _)

theorem Small.weaken (h : Small S n p) (e : k ≤ n) : Small S k p := by
  induction h with
  | discard h => exact discard h
  | term d g => exact term (e.trans d) g
  | add _ _ u v => exact u.add v

theorem Small.split (h : Small S n p) : ∃ v, Block S n v ∧ Small S (n+1) (p-v) := by
  induction h with
  | discard h => exact ⟨0,Block.zero,by rw [sub_zero]; exact discard h⟩
  | @term k p d g =>
    rcases d.eq_or_lt with rfl|h'
    · exact ⟨p,g,by rw [sub_self]; exact Small.zero⟩
    · exact ⟨0,Block.zero,by rw [sub_zero]; exact term (by omega : n+1 ≤ k) g⟩
  | @add p q _ _ u v =>
    obtain ⟨x,hx,h⟩ := u
    obtain ⟨y,hy,k⟩ := v
    exact ⟨_,hx.add hy,by rw [add_sub_add_comm]; exact h.add k⟩

theorem by_spectrum (hp : p ∈ S.space) (hv : p ∈ finite)
    (e : Spectrum (-1/3) (fun k => n ≤ k) (fun t => view (sweep S.base t p))) :
    Small S n p := by
  refine (sweep_flow S.base).split view faithful (S.space ⊓ finite)
    (fun v a => ⟨S.scale 1 v a.1,sweep_finite _ _ a.2⟩) ⟨hp,hv⟩ e
    Small.zero (fun a b => a.add b) ?_
  exact fun i hi v h t => Small.term hi ⟨h.1,h.2,t⟩

theorem Block.normal (h : Block S n p) (N : R) : Small S n (act (B.op N) p) :=
  by_spectrum (S.normal N h.mem) (finite_op B N h.poly) (full_spectrum B N h.eigen)

theorem Small.normal (h : Small S n p) (N : R) : Small S n (act (B.op N) p) := by
  induction h with
  | discard h => exact discard (S.preserves_null (S.normal N) h)
  | term d g => exact (g.normal N).weaken d
  | add _ _ u v => rw [map_add]; exact u.add v

#print axioms Small.split
#print axioms by_spectrum
#print axioms Block.normal
#print axioms Small.normal
end Family
end Order

end ADM.Quantum.Response
