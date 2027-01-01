import GraphKinematicsFace

/-! # The DeWitt coefficient at a point, independent of spatial differentiability

Freeze the fields at a single point, so no affine connection enters
`Symbol.A`. The metric and its inverse may simply be complexifications
of a real pair. The scalar momentum slot is retained.
-/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Fibre
open TorusSpace

def frozen : ADM.Chart ℂ where
  d _ := 0
  commute _ _ _ := rfl

def freeze (Q B : ADM.Tensor ℂ) (v w : ℂ) (hq : Sym Q) (hb : Sym B)
    (hu : act B Q = delta) (hw : v*w = 1) : Metric frozen where
  q := Q
  b := B
  v := v
  w := w
  G := 0
  sq := hq
  sb := hb
  inverse := hu
  volume := hw
  torsion _ _ _ := rfl
  metric := by intros; simp [frozen]
  parallel := by intros; simp [frozen]

variable (g : Metric frozen)

def covector (p : ℂ) : Symbol.Field ℂ := ((p * half ℂ * g.v) • g.b,0)

theorem volume (N p : ℂ) :
    Symbol.A g N (covector g p) = (((-1/4:ℂ)*N*p) • g.q,0) := by
  rw [Symbol.A_eq]
  apply Prod.ext
  · funext i j
    simp only [covector,Symbol.K,both_mul,g.lower_inverse,pair_mul,g.trace_dim,
      Pi.smul_apply,Pi.sub_apply,smul_eq_mul,show half ℂ=(1/2:ℂ) by norm_num [half]]
    linear_combination -(N*p*g.q i j/4)*g.volume
  · simp [covector]

theorem contact (N p r : ℂ) :
    Symbol.contract (covector g p) (Symbol.A g N (covector g r)) =
      (-3/8:ℂ) * (N*(p*r)*g.v) := by
  rw [volume]
  simp only [covector,Symbol.contract,zero_mul,add_zero,pair_mul]
  rw [pair_comm,pair_mul,g.trace_dim,show half ℂ=(1/2:ℂ) by norm_num [half]]
  ring

theorem coincident {N M p r : ℂ} (h : N*p=M*r) :
    Symbol.A g N (covector g p) = Symbol.A g M (covector g r) := by
  rw [volume,volume,mul_assoc,mul_assoc,h]

end Fibre
#print axioms Fibre.freeze
#print axioms Fibre.contact
#print axioms Fibre.coincident
end ADM.GraphKinematics
