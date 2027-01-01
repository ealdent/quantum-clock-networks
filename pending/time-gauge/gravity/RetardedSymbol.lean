import RetardedField

/-! # The true half-lapse commutator on every integrated atom -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


def probe (f : R) : L := Weight.smearedHalf f * scalar

def covector (z : Q) (f : R) : Symbol.Field R :=
  ((volumeCovector z (f * phi z * halfWeight z)).1, f * region.read z halfDensity)

theorem contract (z : Q) (f : R) (p : Symbol.Field R) :
    Symbol.contract (covector z f) p =
      f * phi z * halfWeight z * (g z).dv (both (g z).b p.1) +
        f * region.read z halfDensity * p.2 := by
  rw [← volume_contract]
  simp only [covector,Symbol.contract,volumeCovector,zero_mul,add_zero]

theorem probe_momentum (z : Q) (f : R) :
    region.mom z (probe f) = pack (covector z f) := by
  apply mom_of_symmetric z _ (covector z f) (volume_symmetric z (f * phi z * halfWeight z))
  intro p hs
  rw [probe,Weight.smearedHalf,Region.velocity_mul,Region.velocity_mul,
    Region.velocity_const,zero_mul,zero_add,velocity_halfDensity,velocity_v,velocity_scalar,
    project_pack _ hs,unpack_pack,Region.read_const,read_scalar,map_mul,Region.read_const,
    Symbol.test,contract]
  change avg _ = avg _
  congr 1
  ring

theorem action_q (N f : R) (z : Q) :
    (Symbol.A (g z) N (covector z f)).1 =
      ((-1 / 4 : ℝ) • (N * (f * phi z * halfWeight z))) • (g z).q :=
  congrArg Prod.fst (volume_symbol z N (f * phi z * halfWeight z))

theorem action_scalar (N f : R) (z : Q) :
    (Symbol.A (g z) N (covector z f)).2 =
      N * half R * (g z).w * (f * region.read z halfDensity) := by
  rw [Symbol.A_eq]
  rfl

/-- The factor two is the cross term in the kinetic operator. -/
theorem symbol (z : Q) (r f : R) :
    region.atPoint z (direction (r*f)) =
      (kernel (r * region.read z Half.factor)).A z (region.mom z (probe f)) +
      (kernel (r * region.read z Half.factor)).A z (region.mom z (probe f)) := by
  rw [read_direction,kernel_A,probe_momentum,unpack_pack]
  funext j
  rcases j with _|⟨i,k⟩
  · simp only [Pi.add_apply,pack,action_scalar,psi,map_mul,read_c,read_w]
    have hv := congrArg (region.read z) Half.factor_half
    rw [map_mul,map_one] at hv
    apply eval_ext
    intro x
    have e := congrArg (eval x) hv
    simp only [map_mul,map_one,map_add] at e ⊢
    rw [show eval x (half R) = 1 / 2 from rfl]
    linear_combination -(eval x r * eval x f * eval x (g z).w) * e
  · simp only [Pi.add_apply,pack,action_q,Pi.smul_apply,smul_eq_mul,chi,weight,map_mul,
      read_c,read_w,read_scalar,halfWeight,← Half.factor_eq]
    have he := congrArg (region.read z) Half.factor_sq
    rw [map_pow,read_w] at he
    apply eval_ext
    intro x
    rw [← he]
    simp only [constR,AlgHom.commutes,map_mul,map_ofNat,map_smul,smul_eq_mul,map_pow,map_add]
    rw [show eval x (half R) = 1 / 2 from rfl,
      show algebraMap ℝ ℝ (-1/8) = -1 / 8 from rfl]
    ring

theorem rate (z : Q) (r f : R) (a : L) :
    region.calculus.value z (V (r*f) a) =
      2 * region.calculus.value z (Half.halfGamma r (probe f) a) := by
  rw [Half.halfGamma_at,((normal _ _ _).sym z).on_atom]
  change avg (region.read z (V (r*f) a)) =
    2 * pairing (region.mom z (probe f))
      ((kernel (r * region.read z Half.factor)).A z (region.mom z a))
  rw [read_V,symbol,map_add,map_add,region.euler,
    (kernel (r * region.read z Half.factor)).sym,two_mul]

theorem kinetic (r f : R) (a : L) :
    Half.halfK r (mult (probe f) (atom a)) = -atom (V (r*f) a) := by
  rw [Half.halfK_product]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,Submodule.coe_neg,
    Pi.neg_apply,atom_apply,rate,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

def response (u : Interaction) (Λ : ℝ) (r f : R) : Module.End ℂ Wave :=
  -br (Half.halfH u Λ r) (mult (probe f))

theorem response_atom (u : Interaction) (Λ : ℝ) (r f : R) (a : L) :
    response u Λ r f (atom a) = atom (V (r*f) a) := by
  have h := LinearMap.congr_fun (mult_comm (Half.halfU u Λ r) (probe f)) (atom a)
  change mult _ (mult _ (atom a)) = mult _ (mult _ (atom a)) at h
  rw [response,LinearMap.neg_apply,br_apply,Half.halfH_base,LinearMap.add_apply,
    LinearMap.add_apply,Half.halfK_atom,zero_add,h,kinetic,add_sub_cancel_right,neg_neg]

#print axioms probe_momentum
#print axioms symbol
#print axioms kinetic
#print axioms response_atom
end ADM.Quantum.Retarded
