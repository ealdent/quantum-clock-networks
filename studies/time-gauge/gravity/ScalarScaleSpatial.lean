import ScalarScaleBase
import ResponseScale

/-! # Scalar rescaling transports local Euler momenta and all spatial shifts -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

def scalarFactor (s : ℝ) : J → ℝ
  | none => Real.exp s
  | some _ => 1

def scalarJac (s : ℝ) : Module.End ℝ (Fields J) where
  toFun v j := scalarFactor s j • v j
  map_add' v w := by funext j; exact smul_add _ _ _
  map_smul' x v := by funext j; exact smul_comm (scalarFactor s j) x (v j)

theorem scalarJac_proj (s : ℝ) (v : Fields J) :
    scalarJac s (project region.flip v) = project region.flip (scalarJac s v) := by
  funext j
  change scalarFactor s j • ((2:ℝ)⁻¹ • (v j + v (region.flip j))) =
    (2:ℝ)⁻¹ • (scalarFactor s j • v j + scalarFactor s (region.flip j) • v (region.flip j))
  have h : scalarFactor s (region.flip j) = scalarFactor s j := by cases j <;> rfl
  rw [h,smul_comm,smul_add]

theorem scalarJac_val (s : ℝ) (z : Q) : (rescalar s z).val = scalarJac s z.val := by
  funext j
  cases j with
  | none => rfl
  | some ij => exact (one_smul ℝ (z.val (some ij))).symm

theorem scalarJac_move (s : ℝ) (z : Q) (v : Fields J) :
    (fun t => rescalar s (region.move z v t)) =ᶠ[𝓝 (0:ℝ)]
      (fun t => region.move (rescalar s z) (scalarJac s v) t) := by
  filter_upwards [region.near _ z.property v,
    region.near _ (rescalar s z).property (scalarJac s v)] with r hv hs
  apply Subtype.ext
  rw [scalarJac_val,Region.move,Region.move,dif_pos hv,dif_pos hs]
  simp only [map_add,map_smul,scalarJac_proj,scalarJac_val]

theorem scalarJac_pair (s : ℝ) (p v : Fields J) :
    pairing (scalarJac s p) v = pairing p (scalarJac s v) := by
  rw [pairing_def,pairing_def]
  apply Finset.sum_congr rfl
  intro j _
  change avg ((scalarFactor s j • p j) * v j) = avg (p j * (scalarFactor s j • v j))
  rw [smul_mul_assoc,mul_smul_comm]

theorem scalarLabel_mom (s : ℝ) (z : Q) (a : L) :
    region.mom z (scalarLabel s a) = scalarJac s (region.mom (rescalar s z) a) := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,scalarJac_pair]
  apply (region.first_var z (scalarLabel s a) v).unique
  apply (region.first_var (rescalar s z) a (scalarJac s v)).congr_of_eventuallyEq
  filter_upwards [scalarJac_move s z v] with r h
  rw [scalarLabel_read,h]

theorem scalarJac_pack (s : ℝ) (p : Fields J) :
    unpack (scalarJac s p) = ((unpack p).1,Real.exp s • (unpack p).2) := by
  have e : unpack (scalarJac s p) = ((1:ℝ) • (unpack p).1,Real.exp s • (unpack p).2) := rfl
  rw [e,one_smul]

theorem scalar_tangent (s : ℝ) (X : Vec R) (z : Q) :
    (tangent X).X (rescalar s z) = scalarJac s ((tangent X).X z) := by
  rw [tangent_X,tangent_X]
  funext j
  cases j with
  | none =>
    change chart.dir X (phi (rescalar s z)) = Real.exp s • chart.dir X (phi z)
    simp only [rescalar_phi,Electric.Chart.dir,Derivation.map_smul,mul_smul_comm,Finset.smul_sum]
  | some ij => exact (one_smul ℝ _).symm

theorem scalar_shift (s : ℝ) (X : Vec R) (z : Q) (a : L) :
    v₀ (rescalar s z) ((tangent X).S a) = v₀ z ((tangent X).S (scalarLabel s a)) := by
  rw [(tangent X).value,(tangent X).value,scalar_tangent]
  change pairing _ _ = pairing (region.mom z (scalarLabel s a)) _
  rw [scalarLabel_mom,scalarJac_pair]
  rfl

theorem scalar_shift_poly (s : ℝ) (X : Vec R) (z : Q) (p : Poly L) :
    Poly.ev (v₀ (rescalar s z)) (Poly.delta (tangent X).S p) =
      Poly.ev (v₀ z) (Poly.delta (tangent X).S (relabelScalar s p)) := by
  induction p with
  | lit => simp only [relabelScalar,Poly.ev_delta_lit]
  | atom => exact scalar_shift s X z _
  | add _ _ h k => rw [relabelScalar,Poly.ev_delta_add,Poly.ev_delta_add,h,k]
  | mul _ _ h k =>
    rw [relabelScalar,Poly.ev_delta_mul,Poly.ev_delta_mul,relabelScalar_ev,relabelScalar_ev,h,k]

theorem rho_D (s : ℝ) (X : Vec R) : rho s * D X = D X * rho s := by
  apply LinearMap.ext
  intro p
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  simp only [Module.End.mul_apply,D,rho_eval,rho_wave,Calculus.D_wave]
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,Domain.wave,Domain.amp,scalar_shift_poly]

#print axioms scalarJac_move
#print axioms scalarLabel_mom
#print axioms scalar_tangent
#print axioms rho_D

end ADM.Quantum.Response.Order
