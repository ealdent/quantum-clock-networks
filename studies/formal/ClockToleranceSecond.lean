import Formal.ClockToleranceBoundary

/-!
Choose the smaller root on the zero-far boundary.
The supporting inequality proves optimality against
all rules of no greater cost.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

def high (n q : ℝ) := 1-2*n*root n q

variable {n q y : ℝ} (h : 0 < n)
include h
theorem smaller (f : y ∈ Set.Icc 0 (n/denom n)) (e : path n y=q) : root n q = y := by
  have a := (sign h f).2.1
  let c := 2*n+1
  have z : 0 ≤ c-(c^2+1)*y := by
    unfold c
    unfold other at a
    exact le_of_lt (by linarith)
  have u : (c^2+1)*q-1=(c-(c^2+1)*y)^2 := by
    rw [← e]
    unfold c path disk other
    ring
  change (c-Real.sqrt ((c^2+1)*q-1))/(c^2+1) = _
  rw [u,Real.sqrt_sq z,sub_sub_cancel,mul_div_cancel_left₀ _ (by positivity)]

theorem boundary (a : kink n ≤ q) (b : q ≤ 1) : highest n q (high n q) := by
  obtain ⟨v,f,e⟩ := crossing h a b
  obtain ⟨l,p,w⟩ := sign h f
  have m : cap n (other n v) v = 1 := sub_add_cancel _ _
  let u := build h w f.1 m.le
  have c : u.cost=q := (build_cost ..).trans e
  have z : u.hit = high n q := by
    rw [high,smaller h f e]
    change other n v+(v+(1-cap n (other n v) v)/width n)=_
    rw [m,sub_self,zero_div,other]
    ring
  refine ⟨⟨u,c.le,z⟩,?_⟩
  rintro _ ⟨s,d,rfl⟩
  rw [← z]
  apply directed h
  unfold u
  rw [build_x,build_y]
  exact support h s (d.trans e.ge) p l (Or.inr m)

end ClockNetwork.Tolerance
