import ScalarIdealScale

/-! # Spatial action and finite scalar support on the restricted algebra -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000


variable {p : Wave} {a : L} {d : ℤ}

theorem safe_scalarPoly : safe ≤ scalarPoly := by
  intro p hp
  refine safe_induction hp (P := fun u => u ∈ scalarPoly) scalarPoly.zero_mem ?_
    scalarPoly.add_mem (fun c _ h => scalarPoly.smul_mem c h)
    (fun ha _ _ ih => ha.preserves ih)
  change Spectrum 1 _ (fun s => forget (rho s seed))
  simp only [rho_seed]
  have h := Spectrum.term (d := 1) (P := fun _ => True) (j := 0) (forget seed) trivial
  simpa only [char_const,one_smul] using h

theorem ShiftsScalar.tangent_label (ha : ShiftsScalar d (mult a)) (X : Vec R) :
    ShiftsScalar d (mult ((tangent X).S a)) := by
  apply ShiftsScalar.of_atom
  have e := (ha.atom_eigen.comm (fun s => rho_D s X)).scale ((-Complex.I)⁻¹)
  rw [D_atom,inv_smul_smul₀ (neg_ne_zero.mpr Complex.I_ne_zero)] at e
  exact e

theorem safe_D (X : Vec R) (hp : p ∈ safe) : D X p ∈ safe := by
  refine safe_induction hp (P := fun u => D X u ∈ safe) ?_ ?_ ?_ ?_ ?_
  · change D X 0 ∈ safe
    rw [map_zero]; exact safe.zero_mem
  · change D X seed ∈ safe
    rw [D_seed]; exact safe.zero_mem
  · intro u v hu hv
    rw [map_add]; exact safe.add_mem hu hv
  · intro c u hu
    rw [map_smul]; exact safe.smul_mem c hu
  · intro d a u ha hd hu ih
    rw [commute_apply,D_mul,LinearMap.smul_apply]
    exact safe.add_mem (safe.smul_mem _ (safe_mult (ha.tangent_label X) hd hu))
      (safe_mult ha hd ih)

theorem away_D (X : Vec R) (hp : p ∈ away) : D X p ∈ away := by
  refine away_induction hp (P := fun u => D X u ∈ away) ?_ ?_ ?_ ?_
  · change D X 0 ∈ away
    rw [map_zero]; exact away.zero_mem
  · intro u v hu hv
    rw [map_add]; exact away.add_mem hu hv
  · intro c u hu
    rw [map_smul]; exact away.smul_mem c hu
  · intro d a u ha hd hu
    rw [commute_apply,D_mul,LinearMap.smul_apply]
    exact away.add_mem (away.smul_mem _ (safe_to_away (ha.tangent_label X) hd hu))
      (safe_to_away ha hd (safe_D X hu))

#print axioms safe_scalarPoly
#print axioms safe_D
#print axioms away_D
end ADM.Quantum.Response.Order
