import NormalSymbol
import ForcedMetric
import ChernTopSmooth

/-! # The conformal directions selected by the undensitized ADM principal part -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

def squareDensity : L := metric.v * metric.v

/-- A single contraction. The Heisenberg action is twice this vector field. -/
def step (a : L) (z : Q) := (kernel 1).A z (region.mom z a)

theorem gamma_step (z : Q) (a b : L) :
    region.calculus.value z (Γ a b) = avg (region.velocity z b (step a z)) := by
  rw [gamma_at,region.euler,(kernel 1).sym z,region.euler,step]

theorem square_mom (z : Q) :
    region.mom z squareDensity = pack (volumeCovector z (2*(g z).v)) := by
  apply mom_of_symmetric _ _ _ (volume_symmetric _ _)
  intro u hu
  rw [squareDensity,Region.velocity_mul,velocity_v,read_v,project_pack _ hu,
    unpack_pack,Symbol.test,volume_contract]
  congr 1
  ring

theorem reciprocal_mom (z : Q) :
    region.mom z metric.w = pack (volumeCovector z (-((g z).w)^2)) := by
  apply mom_of_symmetric _ _ _ (volume_symmetric _ _)
  intro u hu
  rw [velocity_w,project_pack _ hu,unpack_pack,Symbol.test,volume_contract]
  apply congrArg avg
  have e := congrArg (fun a => region.velocity z a (pack u)) metric.volume
  have e0 : region.velocity z 1 (pack u) = 0 := by
    simpa only [map_one] using region.velocity_const z (pack u) 1
  simp only [Region.velocity_mul,velocity_v,velocity_w,read_v,read_w,e0,project_pack _ hu,
    unpack_pack] at e
  apply eval_ext
  intro x
  have m := congrArg (eval x) e
  have h := congrArg (eval x) (g z).volume
  simp only [map_mul,map_add,map_neg,map_zero,map_pow,map_one] at m h ⊢
  linear_combination eval x (g z).w * m - eval x ((g z).dw (both (g z).b u.1)) * h

theorem stepVolume {a : L} {f : R} {z : Q}
    (ha : region.mom z a = pack (volumeCovector z f)) :
    step a z = pack (((-1/4:ℝ) • f) • (g z).q,0) := by
  rw [step,kernel_A,ha,unpack_pack,volume_symbol,one_mul]

theorem stepV (z : Q) :
    step metric.v z = pack (((-1/4:ℝ) • (1:R)) • (g z).q,0) :=
  stepVolume (metric_volume_mom z)

theorem stepL (z : Q) :
    step squareDensity z = pack (((-1/4:ℝ) • (2*(g z).v)) • (g z).q,0) :=
  stepVolume (square_mom z)

theorem stepW (z : Q) :
    step metric.w z = pack (((-1/4:ℝ) • (-((g z).w)^2)) • (g z).q,0) :=
  stepVolume (reciprocal_mom z)

variable (z : Q) (k : R)

def conf := pack (k • (g z).q, (0:R))

theorem conf_sym : ADM.Sym (k • (g z).q) := by
  intro i j
  simp only [Pi.smul_apply,(g z).sq i j]

theorem conf_v : region.velocity z metric.v (conf z k) =
    (3/2:ℝ) • (k*(g z).v) := by
  rw [conf,velocity_v,project_pack _ (conf_sym z k),unpack_pack]
  have h := volume_conformal z 1 k
  rw [volume_contract,mul_one,one_mul] at h
  exact h

theorem conf_w : region.velocity z metric.w (conf z k) =
    (-3/2:ℝ) • (k*(g z).w) := by
  rw [conf,velocity_w,project_pack _ (conf_sym z k),unpack_pack,Symbol.dw_eq,
    pair_mul,pair_comm (g z).b,(g z).trace_dim]
  apply eval_ext
  intro x
  simp only [map_mul,map_neg,map_smul,map_ofNat,smul_eq_mul]
  rw [show eval x (half R) = 1/2 from rfl]
  ring

theorem conf_b (i j : I) :
    region.velocity z (metric.b i j) (conf z k) = -(k*(g z).b i j) := by
  rw [Forced.inverse_velocity,conf,project_pack _ (conf_sym z k),unpack_pack,
    both_mul,both_act,sym_transpose (g z).sb,← act_assoc,(g z).inverse,delta_act]
  rfl

theorem conf_scalar : region.velocity z scalar (conf z k) = 0 := by
  rw [velocity_scalar,conf,project_pack _ (conf_sym z k),unpack_pack]

#print axioms gamma_step
#print axioms square_mom
#print axioms reciprocal_mom
#print axioms stepVolume
#print axioms stepV
#print axioms stepL
#print axioms stepW
#print axioms conf_sym
#print axioms conf_v
#print axioms conf_w
#print axioms conf_b
#print axioms conf_scalar
end ADM.Quantum.NormalField
