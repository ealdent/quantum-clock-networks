import ForcedBase

/-! # The tensor obtained by polarizing the lapse Hessian -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 200000

def crossGrad (a b : R) : Tensor R :=
  outer (grad chart a) (grad chart b) + outer (grad chart b) (grad chart a)

def principal (m : Metric chart) (a b f : R) : Symbol.Field R :=
  ((f*m.v) • ((pair m.b (crossGrad a b)) • m.b - both m.b (crossGrad a b)),0)

def axis_principal (m : Metric chart) (i : I) (f : R) : Symbol.Field R :=
  principal m (sn i) (sn i) f + principal m (cs i) (cs i) f

#print axioms crossGrad
#print axioms principal
#print axioms axis_principal
end ADM.Quantum.Forced
