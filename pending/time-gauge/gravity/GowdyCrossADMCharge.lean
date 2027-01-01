import GowdyCrossADMSmooth

/-! # The common translation charge is the entire periodicity obstruction

Both normalized field momenta contribute. Their sum at one slice controls
the monodromy on every slice, without separate conditions on the two modes.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Real Cauchy
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

def charge (φ ψ : Field) (t : ℝ) := ∫ x in 0..2*π, current φ ψ (t,x)

variable {φ ψ γ : Field} {s t L R S ε : ℝ} {d j e k : Data}

theorem density_periodic (hφ : Regular φ) (hψ : Regular ψ)
    (hf : Periodic φ) (hh : Periodic ψ) : Periodic (density φ ψ) := by
  intro t ht x
  simp only [density,weight,hf t ht x,hf.energy_eq hφ t ht x,hh.energy_eq hψ t ht x]

theorem current_periodic (hφ : Regular φ) (hψ : Regular ψ)
    (hf : Periodic φ) (hh : Periodic ψ) : Periodic (current φ ψ) := by
  intro t ht x
  simp only [current,weight,hf t ht x,hf.flux_eq hφ t ht x,hh.flux_eq hψ t ht x]

theorem Waves.conserved (hw : Waves φ ψ) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s) (ht : 0 < t) :
    charge φ ψ t = charge φ ψ s := by
  apply sub_eq_zero.mp
  rw [charge,charge,hw.balance hφ hψ hs ht]
  calc
    _ = ∫ _ in s..t, (0:ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => sub_eq_zero.mpr ?_
      simpa only [zero_add] using
        density_periodic hφ.regular hψ.regular hf hh u (time_pos hs ht hu) 0
    _ = 0 := by simp

theorem Primitive.jump (h : Primitive φ ψ γ) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (ht : 0 < t) (x : ℝ) :
    γ (t,x+2*π) - γ (t,x) = charge φ ψ t := by
  have hp : Function.Periodic (fun y => current φ ψ (t,y)) (2*π) :=
    current_periodic hφ.regular hψ.regular hf hh t ht
  let f (y : ℝ) := γ (t,y+2*π) - γ (t,y)
  have hd (y : ℝ) : HasDerivAt f 0 y := by
    have he : HasDerivAt (fun w => γ (t,w+2*π)) (current φ ψ (t,y+2*π)*1) y :=
      (h.x (t,y+2*π) ht).comp (h₂ := fun w => γ (t,w)) y
        ((hasDerivAt_id' y).add_const (2*π))
    refine (he.sub (h.x (t,y) ht)).congr_deriv ?_
    rw [mul_one,show current φ ψ (t,y+2*π) = current φ ψ (t,y) from hp y,sub_self]
  rw [charge,h.space_difference hφ hψ ht]
  simpa only [f,zero_add] using is_const_of_deriv_eq_zero (f := f)
    (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 0

theorem Primitive.periodic_iff (h : Primitive φ ψ γ) (hw : Waves φ ψ)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hf : Periodic φ) (hh : Periodic ψ)
    (hs : 0 < s) : Periodic γ ↔ charge φ ψ s = 0 := by
  constructor
  · intro hg
    rw [← h.jump hφ hψ hf hh hs 0,hg _ hs 0,sub_self]
  · intro hz t ht x
    apply sub_eq_zero.mp
    rw [h.jump hφ hψ hf hh ht,hw.conserved hφ hψ hf hh hs ht,hz]

theorem Slice.charge_eq (h : Slice ε L R φ ψ d j) (hL : 0 < L) (hR : 0 < R)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hf : Periodic φ) :
    translation d j = ε * L * charge φ ψ (R/L) := by
  have ht := div_pos hR hL
  have hc := space_cont (current_smooth hφ hψ).cont ht
  have hg : Continuous (fun x => φ (R/L,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hφ.regular.x (R/L,x) ht).continuousAt
  have hw := space_cont hφ.first_x.cont ht
  have hv := (hg.mul hw).div_const 2
  have hb : (∫ x in 0..2*π, φ (R/L,x) * dx φ (R/L,x)/2) = 0 := by
    have hd (x : ℝ) : HasDerivAt (fun y => φ (R/L,y)^2/4)
        (φ (R/L,x)*dx φ (R/L,x)/2) x := by
      refine (((hφ.regular.x (R/L,x) ht).pow 2).div_const 4).congr_deriv ?_
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      ring
    have hh : φ (R/L,2*π) = φ (R/L,0) := by simpa only [zero_add] using hf _ ht 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hv.intervalIntegrable _ _),hh,sub_self]
  rw [translation,charge]
  simp_rw [h.current hL hR hφ.regular]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (hc.intervalIntegrable _ _) (hv.intervalIntegrable _ _),hb,add_zero]

theorem Slice.zero_iff (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hf : Periodic φ) :
    translation d j = 0 ↔ charge φ ψ (R/L) = 0 := by
  have hn : ε ≠ 0 := fun e => by simp [e] at hε
  rw [h.charge_eq hL hR hφ hψ hf,mul_eq_zero,or_iff_right (mul_ne_zero hn hL.ne')]

theorem Slice.conserved (h : Slice ε L R φ ψ d j) (h' : Slice ε L S φ ψ e k)
    (hL : 0 < L) (hR : 0 < R) (hS : 0 < S) (hw : Waves φ ψ)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hf : Periodic φ) (hh : Periodic ψ) :
    translation d j = translation e k := by
  rw [h.charge_eq hL hR hφ hψ hf,h'.charge_eq hL hS hφ hψ hf,
    hw.conserved hφ hψ hf hh (div_pos hS hL) (div_pos hR hL)]

#print axioms charge
#print axioms density_periodic
#print axioms current_periodic
#print axioms Waves.conserved
#print axioms Primitive.jump
#print axioms Primitive.periodic_iff
#print axioms Slice.charge_eq
#print axioms Slice.zero_iff
#print axioms Slice.conserved
end ADM.Gowdy.Cross.Canonical
