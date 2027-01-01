import ADMVolume
import ADMCurvature

/-! # The gravitational Chern–Simons label in the fixed periodic frame

The trace is in the real three-dimensional tangent representation.
No overall normalization or framing quotient is imposed. -/
noncomputable section
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 1000000
namespace ADM.Chern

variable {A : Type} [CommRing A]

def cyc (f : I → I → I → A) : A := f 0 1 2 + f 1 2 0 + f 2 0 1

def tr (a b : Tensor A) : A := diag (act a b)

variable [Algebra ℝ A]

def density (C : Chart A) (G : Connection A) : A :=
  cyc (fun i j k => tr (slice G i) (dT C j (slice G k) - dT C k (slice G j)) +
    constR A (2/3) * tr (slice G i)
      (act (slice G j) (slice G k) - act (slice G k) (slice G j)))

def response (C : Chart A) (G X : Connection A) : A :=
  cyc (fun i j k => tr (slice X i) (curvature C G j k))

theorem response_zero (C : Chart A) (G : Connection A) : response C G 0 = 0 := by
  simp [response,cyc,tr,diag,act,slice]

#print axioms response_zero
end ADM.Chern

namespace ADM.Quantum.Chern
open TorusSpace Wheeler

def label : L := ADM.Chern.density region.space metric.G

theorem read_label (z : Q) :
    region.read z label = ADM.Chern.density chart (g z).G := by
  simp only [label,ADM.Chern.density,ADM.Chern.cyc,ADM.Chern.tr,diag,act,dT,slice,
    Pi.sub_apply,map_sum,map_mul,map_add,map_sub,Region.read_space,read_G,
    constR,AlgHom.commutes]

theorem value_label (z : Q) : region.calculus.value z label =
    avg (ADM.Chern.density chart (g z).G) :=
  congrArg avg (read_label z)

#print axioms read_label
#print axioms value_label
end ADM.Quantum.Chern
