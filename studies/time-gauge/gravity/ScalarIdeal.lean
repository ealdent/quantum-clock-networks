import ScalarIdealBlocks
import ScalarIdealRule

/-! # Kinetic closure of the interacting vacuum algebra

No restriction is made on the smooth lapse or on the tensor modes in
the gravitational factors. Scalar and metric derivatives act on the full
original wave. Only afterwards may one restrict to the zero scalar slice. -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000


variable (N : R) {p q : Wave}

theorem properMatter_rule : PairRule (-2) (properMatter N) where
  degree := properMatter_shifts N
  unit := properMatter_seed N
  single := properMatter_atom N
  pair a b := ⟨_,properMatter_double N a b,Or.inr ⟨rfl,properMatter_null N⟩⟩

theorem properMetric_rule : PairRule 0 (properMetric N) where
  degree := properMetric_shifts N
  unit := by
    rw [properMetric,LinearMap.sub_apply,gravK_seed,properMatter_seed,sub_zero]
  single a := by
    rw [properMetric,LinearMap.sub_apply,gravK_atom,properMatter_atom,sub_zero]
  pair a b := ⟨_,properMetric_double N a b,Or.inl rfl⟩

theorem safe_properMetric (hp : p ∈ safe) : properMetric N p ∈ safe :=
  (properMetric_rule N).on_safe hp

theorem away_properMetric (hp : p ∈ away) : properMetric N p ∈ away :=
  (properMetric_rule N).on_away hp

theorem away_properMatter (hp : p ∈ away) : properMatter N p ∈ away :=
  (properMatter_rule N).on_away hp

theorem safe_properMatter (hp : p ∈ safe) : properMatter N p ∈ safe :=
  (properMatter_rule N).on_safe hp

theorem safe_gravK (hp : p ∈ safe) : gravK N p ∈ safe := by
  have e := safe.add_mem (safe_properMetric N hp) (safe_properMatter N hp)
  rwa [properMetric,LinearMap.sub_apply,sub_add_cancel] at e

theorem away_gravK (hp : p ∈ away) : gravK N p ∈ away := by
  have e := away.add_mem (away_properMetric N hp) (away_properMatter N hp)
  rwa [properMetric,LinearMap.sub_apply,sub_add_cancel] at e

theorem safe_scalarK (hp : p ∈ safe) : scalarK p ∈ safe := by
  rw [←properMatter_one]
  exact safe_properMatter _ hp

theorem away_scalarK (hp : p ∈ away) : scalarK p ∈ away := by
  rw [←properMatter_one]
  exact away_properMatter _ hp

/-- A scalar kinetic operator kills the whole quotient. Its action
on a degree-zero representative would have negative degree. -/
theorem safe_properMatter_away (hp : p ∈ safe) : properMatter N p ∈ away := by
  obtain ⟨q,_,eq,dq⟩ := safe_projection hp
  have e : properMatter N q = 0 :=
    negative_zero ((properMatter_shifts N).on_eigen eq) (by norm_num)
  have h := away_properMatter N dq
  rwa [map_sub,e,sub_zero] at h

theorem safe_scalarK_away (hp : p ∈ safe) : scalarK p ∈ away := by
  rw [←properMatter_one]
  exact safe_properMatter_away _ hp

/-- Kinetic descent takes the metric block of any representative with
the same restriction. This compares actual ADM evaluations. -/
theorem safe_metric_descent (hp : p ∈ safe) (h : p - q ∈ away) (z : Q) :
    (gravK N p).val (fixed z 0) = (properMetric N q).val (fixed z 0) := by
  have e := away_zero (away_properMetric N h) z
  rw [map_sub,Submodule.coe_sub,Pi.sub_apply,sub_eq_zero] at e
  rw [←e,properMetric,LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,
    away_zero (safe_properMatter_away N hp),sub_zero]

#print axioms properMatter_rule
#print axioms properMetric_rule
#print axioms safe_gravK
#print axioms away_gravK
#print axioms safe_scalarK
#print axioms away_scalarK
#print axioms safe_properMatter_away
#print axioms safe_scalarK_away
#print axioms safe_metric_descent
end ADM.Quantum.Response.Order
