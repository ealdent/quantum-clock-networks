import ExpandingFourthBase

/-! # Isolating the covariant curvature bracket from the coupled scalar theory -/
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

/-- The pure-metric symbol has no scalar component. Its variation from
zero scalar data stays on the zero scalar slice. -/
theorem free_contract (N M : R) {z : Q} (hz : phi z = 0)
    {a : L} (ha : Geometry a) :
    v₀ z (γ N a (U M)) = -v₀ z (γ N a (principal M)) := by
  rw [gamma_symm N z a,gamma_symm N z a,γ,((normal _ _ _).sym z).on_atom,
    ((normal _ _ _).sym z).on_atom]
  let h := Symbol.A (g z) N (unpack (region.mom z a))
  have he : h.2 = 0 := by
    change N * half R * (g z).w * region.mom z a none = 0
    rw [ha.no_scalar,mul_zero]
  have hs : Sym h.1 := Symbol.A_sym _ _ _ (momentum_symmetric z a)
  apply (region.first_var z (U M) (pack h)).unique
  apply (region.first_var z (principal M) (pack h)).neg.congr_of_eventuallyEq
  filter_upwards [move_line z h hs] with t ht
  apply free_smeared
  change (region.move z _ t).val none = 0
  rw [ht,Pi.add_apply,Pi.smul_apply]
  change phi z + t • h.2 = 0
  rw [hz,he,smul_zero,add_zero]

/-- The proper-lapse curvature cross identity holds at arbitrary scalar profiles.
The zero-scalar restriction only enters the proof. -/
theorem pure_cross (N M : R) {a : L} (ha : Geometry a) (hs : Static a) :
    pairAt N (ofLabel a) (ofLabel (principal M)) =
      pairAt M (ofLabel a) (ofLabel (principal N)) := by
  rw [pairAt_label,pairAt_label,ofLabel_eq]
  intro z
  have e := sym_cross N M _ ((static_iff a).mp hs)
  rw [HJ.curvature,HJ.curvature,pairAt_label,pairAt_label,ofLabel_eq] at e
  have p := e (fixed z 0)
  have hz : phi (fixed z 0) = 0 := rfl
  rw [free_contract N M hz ha,free_contract M N hz ha,
    metric_contract ha (metric_principal M) N,metric_contract ha (metric_principal N) M] at p
  exact neg_injective p

#print axioms free_contract
#print axioms pure_cross
end ADM.Quantum.Response.Fourth
