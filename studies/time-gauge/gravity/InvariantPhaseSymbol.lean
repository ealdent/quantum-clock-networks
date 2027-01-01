import InvariantPhaseDerivative
import ADMVolumeOperators

/-! # Exact ADM momentum and kinetic map for scalar-weighted volume

The metric variation is the smeared volume covector. The independent
scalar component contributes the ordinary scalar derivative times the
metric density. Both enter the same Einstein kinetic map.
-/
noncomputable section
namespace ADM.Quantum.InvariantPhase
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 850000

variable {a da : L}

def covector (z : Q) (a da : L) : Symbol.Field R :=
  ((volumeCovector z (region.read z a)).1,(g z).v*region.read z da)

theorem contract (z : Q) (a da : L) (u : Symbol.Field R) :
    Symbol.contract (covector z a da) u =
      region.read z a * (g z).dv (both (g z).b u.1) + (g z).v*region.read z da*u.2 := by
  rw [← volume_contract]
  simp only [covector,Symbol.contract,volumeCovector,zero_mul,add_zero]

theorem weighted_mom (z : Q) (h : Slope a da) :
    region.mom z (metric.v*a) = pack (covector z a da) := by
  apply mom_of_symmetric z _ (covector z a da) (volume_symmetric z (region.read z a))
  intro u hu
  rw [Region.velocity_mul,velocity_v,h z,velocity_scalar,project_pack _ hu,
    unpack_pack,read_v,Symbol.test,contract]
  change avg _ = avg _
  congr 1
  ring

theorem action (N : R) (z : Q) (a da : L) :
    Symbol.A (g z) N (covector z a da) =
      (((-1/4:ℝ) • (N*region.read z a)) • (g z).q,(1/2:ℝ) • (N*region.read z da)) := by
  apply Prod.ext
  · have he := congrArg Prod.fst (volume_symbol z N (region.read z a))
    exact he
  · rw [Symbol.A_eq]
    change N*half R*(g z).w*((g z).v*region.read z da) = (1/2:ℝ) • (N*region.read z da)
    rw [Algebra.smul_def]
    change _ = half R * (N*region.read z da)
    calc
      _ = (half R * (N*region.read z da)) * ((g z).v*(g z).w) := by ring
      _ = _ := by rw [(g z).volume,mul_one]

theorem kernel_weight (N : R) (z : Q) (h : Slope a da) :
    (kernel N).A z (region.mom z (metric.v*a)) =
      pack (((-1/4:ℝ) • (N*region.read z a)) • (g z).q,(1/2:ℝ) • (N*region.read z da)) := by
  rw [kernel_A,weighted_mom z h,unpack_pack,action]

theorem kernel_Cn (N : R) (z : Q) (n : ℕ) :
    (kernel N).A z (region.mom z (metric.v*Cn n)) =
      pack (((-1/4:ℝ) • (N*region.read z (Cn n))) • (g z).q,
        (1/2:ℝ) • (N*region.read z (dCn n))) :=
  kernel_weight N z (slope_Cn n)

theorem kernel_Sn (N : R) (z : Q) (n : ℕ) :
    (kernel N).A z (region.mom z (metric.v*Sn n)) =
      pack (((-1/4:ℝ) • (N*region.read z (Sn n))) • (g z).q,
        (1/2:ℝ) • (N*region.read z (dSn n))) :=
  kernel_weight N z (slope_Sn n)

#print axioms contract
#print axioms weighted_mom
#print axioms action
#print axioms kernel_weight
#print axioms kernel_Cn
#print axioms kernel_Sn
end ADM.Quantum.InvariantPhase
