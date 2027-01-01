import OrderFamilySpectrum

/-! # Stability of the uniform scalar degree restriction under interaction -/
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
variable {U : Submodule ℂ E} {A B : Op}

theorem act_add (A B : Op) (v : E) : act (A+B) v = act A v + act B v := rfl

theorem act_scale (b : ℂ) (A : Op) (v : E) : act (b • A) v = b • act A v := rfl

theorem act_br (A B : Op) (v : E) : act (br A B) v = act A (act B v) - act B (act A v) :=
  funext fun j => br_apply A B (v j)

def Preserves (U : Submodule ℂ E) (A : Op) := ∀ ⦃v⦄, v ∈ U → act A v ∈ U

theorem Preserves.bracket (h : Preserves U A) (e : Preserves U B) : Preserves U (br A B) := by
  intro v hv
  rw [act_br]
  exact U.sub_mem (h (e hv)) (e (h hv))

theorem Preserves.tilt {a : L} (h : Preserves U A) (e : Preserves U (mult a)) (b : ℂ) :
    Preserves U (Response.tilt b a A) := by
  intro v hv
  rw [Response.tilt,act_add,act_add,act_scale,act_scale]
  exact U.add_mem (U.add_mem (h hv) (U.smul_mem _ ((h.bracket e) hv)))
    (U.smul_mem _ (((h.bracket e).bracket e) hv))

theorem finite_of_spin (h : ∀ i v, Projection.Eigen spin 1 i v → act A v ∈ finite) :
    Preserves finite A := by
  intro v hv
  refine by_spin (M := fun p => act A p ∈ finite) hv ?_ ?_ h
  · change act A 0 ∈ finite
    rw [map_zero]; exact finite.zero_mem
  · intro x y hx hy
    rw [map_add]; exact finite.add_mem hx hy

theorem finite_shift {j : ℤ} (h : ShiftsScalar j A) : Preserves finite A := by
  apply finite_of_spin
  intro i v hv
  exact from_spin (i := j+i) (spin_iff.mpr (fun n => h.on_eigen (spin_iff.mp hv n)))

theorem finite_H (B : Theory) (N : R) : Preserves finite (H B.u B.Λ N) := by
  apply finite_of_spin
  intro i v hv
  apply uniform_support (P := fun k => scalarOffset (k-i))
    (fun t => view (spin t (act (H B.u B.Λ N) v))) {i-2,i,i+2,i+3,i+4}
  · intro j e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    unfold scalarOffset at e
    omega
  exact fun j => scalar_normal_offsets B.model B.Λ N (spin_iff.mp hv j)

theorem finite_op (B : Theory) (N : R) : Preserves finite (B.op N) :=
  (((finite_H B N).tilt (finite_shift (ShiftsScalar.metric volume_geom)) _).tilt
    (finite_shift (ShiftsScalar.metric ricci_geom)) _).tilt (finite_shift square_degree) _

#print axioms Preserves.tilt
#print axioms finite_shift
#print axioms finite_H
#print axioms finite_op
end Family
end Order

end ADM.Quantum.Response
