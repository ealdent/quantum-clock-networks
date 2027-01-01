import ExpandingFourthContraction

/-! # Euler derivative of integrated curvature in all smooth ADM configurations -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

private theorem scalar_zero_test {z : Q} (hz : phi z = 0) (H : Tensor R) (hs : Sym H) :
    pairing (region.mom z A₀) (pack (H,0)) = Symbol.test integral (einstein (g z)) (H,0) := by
  have e := region.first_var z (potentialDensity (.const 0) 0 1) (pack (H,0))
  let p := ((Interaction.const 0).state z)
  have ht : pairing (region.mom z (potentialDensity (.const 0) 0 1)) (pack (H,0)) =
      -Symbol.test integral (einstein (g z)) (H,0) := by
    rw [derivative_potential,project_pack (H,0) hs,unpack_pack]
    exact einstein_potential (g z) p integral (H,0) hz
      (by simp only [p,Interaction.state,Interaction.const,constR,map_zero])
      (by simp only [p,Interaction.state,Interaction.const,map_zero])
  rw [ht] at e
  have s := e.neg
  rw [neg_neg] at s
  apply (region.first_var z A₀ (pack (H,0))).unique
  apply s.congr_of_eventuallyEq
  filter_upwards [move_line z (H,0) hs] with t ht
  have h : phi (region.move z (pack (H,0)) t) = 0 := by
    change (region.move z _ t).val none = 0
    rw [ht,Pi.add_apply,Pi.smul_apply]
    change phi z + t • (0:R) = 0
    rw [hz,smul_zero,add_zero]
  rw [potentialDensity,map_one,one_mul]
  exact free_value h

/-- The scalar component vanishes and the symmetric covariant metric
coordinates are unconstrained apart from the transpose projection. -/
theorem curvature_momentum (z : Q) :
    region.mom z A₀ = pack (einstein (g z)) := by
  apply mom_of_symmetric _ _ _ (einstein_sym (g z))
  intro u hu
  rw [region.euler]
  have e := scalar_zero_test (z:=fixed z 0) rfl u.1 hu
  have hg : g (fixed z 0) = g z := rfl
  rw [ricci_geom.mom (show (g (fixed z 0)).q = (g z).q from rfl),hg] at e
  rw [pairing_unpack,unpack_pack] at e ⊢
  have p : (unpack (region.mom z A₀)).2 = 0 := ricci_geom.no_scalar z
  have s : (einstein (g z)).2 = 0 := rfl
  simp only [Symbol.test,Symbol.contract,p,s,zero_mul] at e ⊢
  exact e

theorem density_value (z : Q) (N : R) :
    v₀ z (γ N A₀ A₀) = avg (N * ((g z).v * invariant (g z))) := by
  rw [γ,((normal _ _ _).sym z).on_atom]
  change pairing (region.mom z A₀) ((kernel N).A z (region.mom z A₀)) = _
  rw [kernel_pairing,curvature_momentum,unpack_pack,Symbol.test,einstein_contraction]
  rfl

#print axioms curvature_momentum
#print axioms density_value
end ADM.Quantum.Response.Fourth
