import HalfSpatial
import HalfFockOrder

/-! # A positive, nontrivial representation of the restricted, densitized ADM algebra

All three generators are symmetric on the same polynomial domain.
The representation has a null ideal. In particular, the structure
shift is zero in the Hilbert quotient. -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

variable {u : Interaction} {Λ : ℝ} (s : Reference (effective u Λ))

abbrev Tests (u : Interaction) (Λ : ℝ) := Space (effective u Λ)

def Jmap := HalfFock.embed.comp (reduce s)

theorem J_apply (p : Tests u Λ) : Jmap s p = HalfFock.embed (reduce s p) := rfl

theorem dense : DenseRange (Jmap s) := by
  intro y
  have h : Set.range (Jmap s) = Set.range HalfFock.embed := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨reduce s p,rfl⟩
    · rintro ⟨q,rfl⟩
      obtain ⟨p,rfl⟩ := reduce_onto s q
      exact ⟨p,rfl⟩
  rw [h]
  exact HalfFock.embed_dense y

theorem J_kernel {p : Tests u Λ} : Jmap s p = 0 ↔ reduce s p = 0 := by
  rw [J_apply,← map_zero HalfFock.embed,HalfFock.embed_injective.eq_iff]

theorem unit_norm : ‖Jmap s (start _)‖ = 1 := by
  rw [J_apply,reduce_unit,HalfFock.embed_one]

def normalOp (N : R) : Module.End ℂ (Tests u Λ) :=
  (halfH u Λ N).restrict (p := domain (Allowed (effective u Λ))) (normal_map s N).closed

def spatialOp (X : Vec R) : Module.End ℂ (Tests u Λ) :=
  (D X).restrict (p := domain (Allowed (effective u Λ))) (spatial_map s X).closed

def structureOp (N M : R) : Module.End ℂ (Tests u Λ) :=
  (Calculus.D (shiftBy metric.w N M)).restrict (p := domain (Allowed (effective u Λ)))
    (structure_zero s N M).closed

theorem normal_image (N : R) (p : Tests u Λ) :
    reduce s (normalOp s N p) = HalfFock.field N * reduce s p :=
  (normal_map s N p).eq _

theorem spatial_image (X : Vec R) (p : Tests u Λ) :
    reduce s (spatialOp s X p) = HalfFock.D X (reduce s p) :=
  (spatial_map s X p).eq _

theorem structure_image (N M : R) (p : Tests u Λ) :
    reduce s (structureOp s N M p) = 0 :=
  (structure_zero s N M p).eq _

theorem normal_sym (N : R) (p q : Tests u Λ) :
    ⟪Jmap s (normalOp s N p),Jmap s q⟫_ℂ = ⟪Jmap s p,Jmap s (normalOp s N q)⟫_ℂ := by
  simp only [J_apply,normal_image]
  exact HalfFock.symmetric_field N _ _

theorem spatial_sym (X : Vec R) (p q : Tests u Λ) :
    ⟪Jmap s (spatialOp s X p),Jmap s q⟫_ℂ = ⟪Jmap s p,Jmap s (spatialOp s X q)⟫_ℂ := by
  simp only [J_apply,spatial_image]
  exact HalfFock.symmetric_D X _ _

theorem structure_null (N M : R) (p : Tests u Λ) :
    Jmap s (structureOp s N M p) = 0 := (J_kernel s).mpr (structure_image s N M p)

theorem transition_kernel (N M : R) :
    ⟪Jmap s (normalOp s N (start _)),Jmap s (normalOp s M (start _))⟫_ℂ =
      (avg (N*M):ℂ) := by
  simp only [J_apply,normal_image,reduce_unit,mul_one,HalfFock.embed_field]

theorem response_nonzero {N : R} (hn : N ≠ 0) :
    Jmap s (normalOp s N (start _)) ≠ 0 := by
  intro h
  have e := transition_kernel s N N
  rw [h,inner_zero_left,← pow_two] at e
  exact (lapse_square_pos hn).ne' (Complex.ofReal_eq_zero.mp e.symm)

theorem not_metric_order (h : ∀ z x, 0 ≤ eval x (region.read z (effective u Λ).val)) :
    ¬ OrderPositive (HalfFock.expect.comp (reduce s)) := by
  apply HalfFock.no_metric_order _ h _ (reduce_unit s)
  · exact (Relates.high s (a := generator (effective u Λ) 1) rfl).eq _
  · exact reduce_mul s

#print axioms dense
#print axioms J_kernel
#print axioms unit_norm
#print axioms normal_sym
#print axioms spatial_sym
#print axioms structure_null
#print axioms transition_kernel
#print axioms response_nonzero
#print axioms not_metric_order
end ADM.Quantum.Half
