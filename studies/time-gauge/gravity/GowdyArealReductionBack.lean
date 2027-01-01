import GowdyArealReductionForce

/-! # Recover the scale momentum equation from the metric constraints -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

open Cauchy
variable {d : Data} {s c L ε : ℝ} {φ γ : Field}

variable {R : ℝ}

def integrand (ε : ℝ) (φ γ : Field) : Field :=
  fun z => ε * (γ z + u φ z - 2 + φ z^2/4)

def piAt (ε L : ℝ) (φ γ : Field) (R : ℝ) :=
  L * total (integrand ε φ γ) (R/L) 0

theorem piAt_eq (h : Trace d (R/L) φ) (ε : ℝ) (γ : Field) :
    piAt ε L φ γ R = logMomentum ε L (R/L) d γ := by
  simp only [piAt,total,zero_add,logMomentum,integrand,u,fun x => (h x).1,fun x => (h x).2]

theorem pi_smooth (hφ : Smooth2 φ) (hγ : Smooth2 γ) (ε : ℝ) :
    Smooth1 (integrand ε φ γ) := by
  intro p hp
  have hh := (hφ.at_point p hp).of_le (m:=1) (by norm_num)
  have hg := (hγ.at_point p hp).of_le (m:=1) (by norm_num)
  exact contDiffAt_const.mul (((hg.add (contDiffAt_fst.mul (hφ.first_t p hp))).sub
    contDiffAt_const).add ((hh.pow 2).div_const 4))

theorem pi_rate (h : Development d s c φ γ) (ht : 0 < s)
    (ε x : ℝ) :
    dt (integrand ε φ γ) (s,x) =
    ε * ((d.p x^2 + d.p x*d.g x)/(2*s) + s*deriv d.g x^2/2) +
      ε*s * dx (dx φ) (s,x) := by
  have hf := h.field.regular
  have hw := h.wave (s,x) ht
  have hp := h.reduced.potential h.potential.regular
  have hd := ((((hp.t (s,x) ht).add ((hasDerivAt_id' s).mul (hf.tt (s,x) ht))).sub_const 2).add
    (((hf.t (s,x) ht).pow 2).div_const 4)).const_mul ε
  refine hd.deriv.trans ?_
  rw [← (h.trace x).1,← (h.trace x).2,← h.trace.dx_eq]
  simp only [wave,energy,Nat.cast_ofNat,pow_one, Nat.reduceSub] at hw ⊢
  rw [show dt (dt φ) (s,x) = dx (dx φ) (s,x) - dt φ (s,x) / s by linarith]
  field_simp
  ring

theorem gradient_jump (h : Development d s c φ γ) (ht : 0 < s) :
    (∫ x in 0..2*π, dx (dx φ) (s,x)) = 0 := by
  have h₁ : Continuous (fun x => dx (dx φ) (s,x)) :=
    space_cont h.field.first_x.dx_cont ht
  have he := h.periodic.space h.field.regular s ht 0
  rw [zero_add] at he
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => dx φ (s,x))
    (fun x _ => h.field.regular.xx (s,x) ht) (h₁.intervalIntegrable _ _), he,sub_self]

theorem integrated_force (h : Development d (R/L) c φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) :
    total (dt (integrand ε φ γ)) (R/L) 0 =
      (∫ x in 0..2*π, pressure ε L R (normalize ε L R d) x) := by
  have ht := div_pos hR hL
  have hc : Continuous (fun x => dx (dx φ) (R/L,x)) := space_cont h.field.first_x.dx_cont ht
  rw [total,zero_add]
  simp_rw [pi_rate h ht ε, ←pressure_eval hε hL hR]
  rw [intervalIntegral.integral_add ((pressure_cont _ _ _ _).intervalIntegrable _ _)
    ((continuous_const.mul hc).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,gradient_jump h ht,mul_zero,add_zero]

/-- Hamilton's equation for the spatially constant momentum. The derivative
of the Hamiltonian holds the canonical pair Q,P fixed. -/
theorem backreaction (h : Development d (R/L) c φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) :
    HasDerivAt (piAt ε L φ γ)
      (-deriv (energyAt ε R (normalize ε L R d)) (log L)) R := by
  have hc := (total_rate (pi_smooth h.field h.potential ε) (div_pos hR hL)).comp R
    ((hasDerivAt_id' R).div_const L)
  have ht := hc.const_mul L
  rw [integrated_force h hε hL hR] at ht
  rw [(force_deriv hL hR ε _).deriv,neg_neg]
  convert ht using 1
  field_simp

#print axioms piAt_eq
#print axioms pi_smooth
#print axioms pi_rate
#print axioms gradient_jump
#print axioms integrated_force
#print axioms backreaction

end ADM.Gowdy.ArealReduction
