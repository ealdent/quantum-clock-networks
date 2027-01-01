import TorusRicciForce
import TorusRicciEntries

/-! # The actual homogeneous fields as a canonical spatial slice -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusModuli.Hamilton (motion)
variable (b : Gauge u) (γ : ℝ → State)

/-- Evaluation at one spatial coordinate as functions of the given log-scale time.
No equation is built into this record. -/
def data (x : Point) : Slice where
  q t := atPoint (u.q (γ t)) x
  b t := atPoint (g (u.z (γ t))).b x
  P t := atPoint (u.W (γ t)).P x
  v t := eval x (g (u.z (γ t))).v
  w t := eval x (g (u.z (γ t))).w
  N t := eval x (b.N (γ t))

variable {b γ} {t : ℝ}

theorem metric_step (h : ADMAt b γ t) (hp : Pure (γ t)) (x : Point) :
    let m := data b γ x
    Step m.q ((2*m.N t) • m.lowered t) t := by
  let z := u.z (γ t)
  let π := (u.W (γ t)).P
  have e : atPoint (motion z (b.N (γ t)) (b.shift (γ t)) π) x =
      (2 * (data b γ x).N t) • (data b γ x).lowered t := by
    have hz : lie chart 0 (g z).q = 0 := by funext i j; simp [lie]
    have hs := (g z).sq
    rw [(hp.gauge h.inside b).2,motion,hz,add_zero,at_smul,at_smul,at_sub,at_smul,
      at_both hs,pair_comm (g z).q π,map_mul,map_mul,map_ofNat,at_pair _ hs]
    change _ = (2 * eval x (b.N (γ t))) • (atPoint (g z).q x *
      (eval x (g z).w • ((atPoint π x * atPoint (g z).q x) -
        ((atPoint π x * atPoint (g z).q x).trace / 2) • (1:M))))
    rw [Matrix.mul_smul,mul_sub,Matrix.mul_smul,mul_one,
      show eval x (half R) = 1/2 from rfl,smul_smul,smul_smul]
    congr 1
    · ring
    · rw [one_div,inv_mul_eq_div]
  dsimp only
  rw [← e]
  exact fun i j => h.metric i j x

theorem momentum_step (h : ADMAt b γ t) (hp : Pure (γ t)) (x : Point) :
    let m := data b γ x
    let Λ := 3*c^2/16
    Step m.P ((-2*m.N t) • (m.K t * m.P t) - (2*m.N t*Λ*m.v t) • m.b t) t := by
  let m := data b γ x
  let Λ := 3*c^2/16
  let z := u.z (γ t)
  let W := u.W (γ t)
  have e : atPoint (physicalRate b (γ t)) x =
      (-2*m.N t) • (m.K t * m.P t) - (2*m.N t*Λ*m.v t) • m.b t := by
    rw [actual_piRate h hp,piRate,Metric.tau,at_smul,at_sub,at_smul,at_sub,at_smul,at_smul,
      at_both W.sym,pair_comm (g z).q W.P,map_mul,map_mul,map_mul,map_mul,map_neg,
      map_ofNat,at_pair _ (g z).sq]
    change m.N t • ((-2*m.w t) • (m.P t * (m.q t * m.P t) -
      ((1/2:ℝ)*(m.P t * m.q t).trace) • m.P t) - (2*Λ*m.v t) • m.b t) = _
    rw [Slice.K,Slice.L,Matrix.smul_mul,sub_mul,Matrix.smul_mul,Matrix.mul_assoc,one_mul,
      one_div,inv_mul_eq_div,smul_sub,smul_smul,smul_smul,smul_smul]
    congr 2 <;> ring
  dsimp only
  rw [← e]
  exact fun i j => h.physical_momentum i j x

theorem energy_eq (h : ADMAt b γ t) (hp : Pure (γ t)) (x : Point) :
    let m := data b γ x
    let Λ := 3*c^2/16
    m.w t * ((m.L t * m.L t).trace - (m.L t).trace ^ 2 / 2) = -(2*Λ*m.v t) := by
  have hv := h.vacuum
  have he := flat_energy _ _ _ (spatial_flat (z := u.z (γ t)) (hp.metric_shift h.inside))
    hv.vanish hv.rho hv.potential hv.energy
  have e := congrArg (eval x) he
  simp only [map_mul,map_neg,map_ofNat,at_kinetic] at e
  exact e

#print axioms metric_step
#print axioms momentum_step
#print axioms energy_eq
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
