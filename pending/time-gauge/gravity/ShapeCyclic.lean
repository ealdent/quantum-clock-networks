import ChernNormScale
import HJRelations

/-! The smeared Chern self-pairing has an exact *local* conformal weight.
Two uses of the polarized cyclic identity move arbitrary smooth smearing
functions from the volume probe to the self-pairing lapse. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048


def source := ofLabel Chern.label

def self (N : R) := pairAt N source source

def traceProbe (h : R) := ofLabel (smearedVolume h)

theorem trace_zero (N h : R) : pairAt N source (traceProbe h) = 0 :=
  Chern.top_zero N (Chern.top_volume h)

theorem shift_self (X : Vec R) (N : R) :
    shiftAt X (self N) = -self (chart.dir X N) := by
  have e : shiftAt X source = 0 := by
    rw [source,shiftAt_label,Chern.tangent_zero]
  rw [self,self,spatial_pair,e,map_zero,LinearMap.zero_apply,map_zero,add_zero,add_zero]

theorem response_symm (N M h : R) :
    pairAt N (traceProbe h) (self M) = pairAt M (traceProbe h) (self N) := by
  have e := sym3 N M (traceProbe h) source source
  rw [sym M (traceProbe h) source,sym N (traceProbe h) source,trace_zero,trace_zero] at e
  simpa only [map_zero,add_zero] using e

theorem shift_probe (N h : R) (a : Integrated) :
    pairAt N (traceProbe h) a = pairAt (N*h) volume a := by
  rw [sym N,sym (N*h)]
  apply Subtype.ext
  funext z
  rw [pairAt_eval,pairAt_eval,traceProbe,volume,momentumAt_label,momentumAt_label,
    normal_A,normal_A]
  change region.calculus.pair _ ((kernel N).A z (region.mom z (smearedVolume h))) =
    region.calculus.pair _ ((kernel (N*h)).A z (region.mom z metric.v))
  rw [kernel_A,kernel_A,volume_mom,metric_volume_mom,unpack_pack,unpack_pack,
    volume_symbol,volume_symbol,mul_one]

theorem exchange (N M h : R) :
    pairAt (N*h) volume (self M) = pairAt (M*h) volume (self N) := by
  rw [← shift_probe,← shift_probe,response_symm]

theorem conformal_self (f N : R) :
    pairAt f volume (self N) = (3/8:ℝ) • self (f*N) := by
  have d := exchange N 1 f
  rw [one_mul,mul_comm N] at d
  have b := exchange (f*N) 1 1
  rw [mul_one,mul_one] at b
  rw [← d,b,trace_pair]
  have h : scaleAt (self (f*N)) = (-3/2:ℝ) • self (f*N) := Chern.self_weight _
  rw [h,smul_smul]
  norm_num

#print axioms response_symm
#print axioms shift_self
#print axioms conformal_self
end ADM.Quantum.ShapeTime
