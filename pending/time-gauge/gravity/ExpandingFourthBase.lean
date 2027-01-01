import ExpandingStatic
import HJRelations

/-! # Pure metric contractions at fixed proper lapse -/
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

/-- A scalar-curvature density smeared by an external lapse. -/
def principal (N : R) : L := region.constant N * A₀

/-- The four-derivative candidate is the proper-lapse ADM self-contraction. -/
def density : L := γ 1 A₀ A₀

theorem metric_principal (N : R) : Geometry (principal N) := by
  intro z p
  apply congrArg avg
  have hg : g (fixed z p) = g z := rfl
  simp only [principal,map_mul,Region.read_const,Conformal.curvature_read,hg]

theorem metric_contract {a b : L} (ha : Geometry a) (hb : Geometry b) (N : R) :
    Geometry (γ N a b) := by
  intro z p
  have e : (g (fixed z p)).q = (g z).q := rfl
  have h : g (fixed z p) = g z := rfl
  rw [γ,((normal _ _ _).sym _).on_atom,((normal _ _ _).sym z).on_atom]
  change pairing (region.mom (fixed z p) a) ((kernel N).A (fixed z p) (region.mom (fixed z p) b)) =
    pairing (region.mom z a) ((kernel N).A z (region.mom z b))
  rw [ha.mom e,hb.mom e,kernel_A,kernel_A,h]

theorem metric_density : Geometry density := metric_contract ricci_geom ricci_geom 1

theorem static_iff (a : L) : Static a ↔ ∀ X, shiftAt X (ofLabel a) = 0 := by
  constructor
  · intro h X
    have e := h X
    rw [D_mul] at e
    apply Subtype.ext
    funext z
    rw [shiftAt_label,ofLabel_eval]
    have p := congrArg (fun B : Op => (B seed).val z) e
    change -Complex.I * (mult ((tangent X).S a) seed).val z = 0 at p
    rw [mult_seed,atom_apply] at p
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp p).resolve_left
      (neg_ne_zero.mpr Complex.I_ne_zero))
  · intro h
    apply static_of_rate
    intro X z
    have e := h X
    rw [shiftAt_label] at e
    rw [← show v₀ z ((tangent X).S a) =
      pairing (region.mom z a) ((tangent X).X z) from (tangent X).value z a]
    exact congrFun (congrArg Subtype.val e) z

theorem static_density : Static density := by
  rw [static_iff,density,← pairAt_label]
  intro X
  have e := (static_iff A₀).mp Response.static_curvature X
  rw [spatial_pair,dir_one,HJ.pair_zero,e,map_zero,map_zero,LinearMap.zero_apply,
    neg_zero,zero_add,zero_add]

theorem free_smeared (M : R) {z : Q} (hz : phi z = 0) :
    v₀ z (U M) = -v₀ z (principal M) := by
  have e := Conformal.energy_split (Interaction.const 0) 0
  rw [grad_eq,show (Interaction.const 0).val = 0 from map_zero (algebraMap ℝ L)] at e
  simp only [constR,mul_zero,map_zero,zero_add] at e
  have he : energy z 0 0 = 0 := by simpa using energy_left z 0 0 0
  apply eq_neg_of_add_eq_zero_left
  change v₀ z (region.constant M * energyDensity (.const 0) 0) +
    v₀ z (region.constant M * A₀) = 0
  rw [← HJ.value_add,← mul_add,e]
  change avg (region.read z _) = 0
  rw [map_mul (region.read z),map_mul (region.read z),read_energy,read_scalar,hz,he,
    mul_zero,mul_zero,map_zero]

#print axioms metric_contract
#print axioms metric_density
#print axioms static_iff
#print axioms static_density
#print axioms free_smeared
end ADM.Quantum.Response.Fourth
