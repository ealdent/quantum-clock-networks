import GowdyCauchyModes
import GowdyCauchyInstability

/-!
# Global Cauchy evolution of polarized vacuum Gowdy data

The constrained state includes the value of γ at x = 0.
Propagating it along with the wave data gives an equivalence between
any two positive-area slices, with composition in arbitrary time order.
No quotient by rigid spatial translations is taken here.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Set
set_option maxHeartbeats 690000

structure State where
  data : Data
  c : ℝ
  periodic : data.Circle
  compatible : data.momentum = 0

namespace State
variable (u : State) {s t r : ℝ}

def evolve (hs : 0 < s) (ht : 0 < t) : State where
  data := u.data.flow hs ht
  c := u.data.gamma s u.c (t,0)
  periodic := Data.flow_circle u.periodic hs ht
  compatible := (Data.flow_momentum u.periodic hs ht).trans u.compatible

theorem develop (hs : 0 < s) :
    Development u.data s u.c (u.data.solution s) (u.data.gamma s u.c) :=
  Data.develop u.periodic u.compatible hs _

theorem evolved_trace (hs : 0 < s) (ht : 0 < t) :
    Development (u.evolve hs ht).data t (u.evolve hs ht).c
      (u.data.solution s) (u.data.gamma s u.c) := by
  have h := u.develop hs
  exact ⟨h.field,h.potential,h.vacuum,h.torus,u.data.flow_trace hs ht,rfl⟩

theorem restart (hs : 0 < s) (ht : 0 < t) :
    let v := u.evolve hs ht
    EqOn (v.data.solution t) (u.data.solution s) halfPlane ∧
    EqOn (v.data.gamma t v.c) (u.data.gamma s u.c) halfPlane :=
  ((u.evolve hs ht).develop ht).unique (u.evolved_trace hs ht) ht

@[ext] theorem ext {u v : State} (hd : u.data = v.data) (hc : u.c = v.c) : u = v := by
  cases u
  cases v
  simp only [State.mk.injEq]
  exact ⟨hd,hc⟩

theorem evolve_self (hs : 0 < s) : u.evolve hs hs = u :=
  ext (u.data.flow_self hs) (u.develop hs).base

theorem evolve_comp (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    (u.evolve hs ht).evolve ht hr = u.evolve hs hr :=
  ext (Data.flow_comp u.periodic hs ht hr)
    ((u.restart hs ht).2 (show (r,0) ∈ halfPlane from hr))

theorem evolve_inverse (hs : 0 < s) (ht : 0 < t) :
    (u.evolve hs ht).evolve ht hs = u := by
  rw [u.evolve_comp, u.evolve_self]

def transfer (hs : 0 < s) (ht : 0 < t) : State ≃ State where
  toFun v := v.evolve hs ht
  invFun v := v.evolve ht hs
  left_inv v := v.evolve_inverse hs ht
  right_inv v := v.evolve_inverse ht hs

theorem transfer_omega (v : State) (hs : 0 < s) (ht : 0 < t) :
    Data.omega ((transfer hs ht) u).data ((transfer hs ht) v).data = Data.omega u.data v.data :=
  Data.flow_omega u.periodic v.periodic hs ht

end State

#print axioms State.develop
#print axioms State.evolved_trace
#print axioms State.restart
#print axioms State.ext
#print axioms State.evolve_self
#print axioms State.evolve_comp
#print axioms State.evolve_inverse
#print axioms State.transfer_omega
end ADM.Gowdy.Cauchy
