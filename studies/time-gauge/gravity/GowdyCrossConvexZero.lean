import GowdyCrossConvexSlice

/-! # Rigidity at zero rescaled energy

Vanishing at one positive time makes both fields constant on the entire
positive cylinder. Any periodic metric completion then has constant γ too.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Convex
open Real Canonical Set
open scoped Interval
set_option maxHeartbeats 750000

variable {φ ψ γ : Field} {s t : ℝ}

theorem derivatives_zero (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s) (hz : E φ ψ s = 0)
    (ht : 0 < t) (x : ℝ) :
    dt φ (t,x) = 0 ∧ dx φ (t,x) = 0 ∧ dt ψ (t,x) = 0 ∧ dx ψ (t,x) = 0 :=
  (E_zero_iff hφ hψ hf hh ht).mp (E_zero hφ hψ hw hf hh hs hz ht) x

theorem constant_field (hφ : Regular φ)
    (h : ∀ u : ℝ, 0 < u → ∀ y : ℝ, dt φ (u,y) = 0 ∧ dx φ (u,y) = 0)
    (hs : 0 < s) (ht : 0 < t) (x : ℝ) : φ (t,x) = φ (s,0) := by
  have hd (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivAt (fun v => φ (v,x)) 0 u := by
    have hp := time_pos hs ht hu
    exact (hφ.t (u,x) hp).congr_deriv (h u hp x).1
  have hx (y : ℝ) : HasDerivAt (fun v => φ (s,v)) 0 y :=
    (hφ.x (s,y) hs).congr_deriv (h s hs y).2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => φ (v,x))
    (f' := fun _ => (0:ℝ)) hd intervalIntegrable_const
  trans φ (s,x)
  · simpa only [intervalIntegral.integral_zero,sub_eq_zero] using he.symm
  exact is_const_of_deriv_eq_zero (f := fun v => φ (s,v))
    (fun y => (hx y).differentiableAt) (fun y => (hx y).deriv) x 0

theorem fields_constant (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s) (hz : E φ ψ s = 0)
    (ht : 0 < t) (x : ℝ) : φ (t,x) = φ (s,0) ∧ ψ (t,x) = ψ (s,0) := by
  have hd := fun u hu x => derivatives_zero hφ hψ hw hf hh hs hz (t := u) hu x
  exact ⟨constant_field hφ.regular (fun u hu y => ⟨(hd u hu y).1,(hd u hu y).2.1⟩) hs ht x,
    constant_field hψ.regular (fun u hu y => (hd u hu y).2.2) hs ht x⟩

theorem E_zero_iff_constant (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s) :
    E φ ψ s = 0 ↔ ∃ a b : ℝ, ∀ t : ℝ, 0 < t → ∀ x : ℝ, φ (t,x) = a ∧ ψ (t,x) = b := by
  constructor
  · exact fun hz => ⟨φ (s,0),ψ (s,0),fun _ ht => fields_constant hφ hψ hw hf hh hs hz ht⟩
  · rintro ⟨a,b,h⟩
    have h₁ (p : ℝ × ℝ) (hp : 0 < p.1) : φ p = (fun _ => a) p := (h _ hp p.2).1
    have h₂ (p : ℝ × ℝ) (hp : 0 < p.1) : ψ p = (fun _ => b) p := (h _ hp p.2).2
    refine (E_zero_iff hφ hψ hf hh hs).mpr fun x => ?_
    rw [dt_congr (g := fun _ => a) h₁ (s,x) hs,dx_congr (g := fun _ => a) h₁ (s,x) hs,
      dt_congr (g := fun _ => b) h₂ (s,x) hs,dx_congr (g := fun _ => b) h₂ (s,x) hs]
    simp [dt,dx]

theorem gamma_constant (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hγ : Regular γ)
    (he : Equations φ ψ γ) (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s)
    (hz : E φ ψ s = 0) (ht : 0 < t) (x : ℝ) : γ (t,x) = γ (s,0) := by
  have hw : Waves φ ψ := fun p hp => ⟨(he p hp).1,(he p hp).2.1⟩
  refine constant_field hγ ?_ hs ht x
  intro u hu y
  obtain ⟨h₁,h₂,h₃,h₄⟩ := derivatives_zero hφ hψ hw hf hh hs hz hu y
  rw [(he (u,y) hu).2.2.1,(he (u,y) hu).2.2.2]
  simp [density,current,Gowdy.energy,Gowdy.flux,h₁,h₂,h₃,h₄]

#print axioms derivatives_zero
#print axioms constant_field
#print axioms fields_constant
#print axioms E_zero_iff_constant
#print axioms gamma_constant
end ADM.Gowdy.Cross.Convex
