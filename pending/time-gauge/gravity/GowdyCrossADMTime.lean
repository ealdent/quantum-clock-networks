import GowdyCrossADMBalance

/-! # Recovering the local time constraint from the global scale equation

The spatial reconstruction makes the time residual independent of x.
Its exact contribution to the scale momentum velocity is 2πε times that
constant. Hence the one global Hamilton equation supplies the missing
local constraint.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Cauchy Real
open ArealReduction (integrand piAt)
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

variable {L R ε : ℝ} {φ ψ γ : Field} {d j : Data}

theorem Slice.local_rate (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (hφ : Regular φ) (hγ : Regular γ)
    (hw : Waves φ ψ) (x : ℝ) :
    dt (integrand ε φ γ) (R/L,x) =
      -ε * scaleSlope L R d j x + ε*(R/L) * dx (dx φ) (R/L,x) +
      ε * residual φ ψ γ (R/L,x) := by
  have ht := div_pos hR hL
  have hd := ((((hγ.t (R/L,x) ht).add
    ((hasDerivAt_id' (R/L)).mul (hφ.tt (R/L,x) ht))).sub_const 2).add
      (((hφ.t (R/L,x) ht).pow 2).div_const 4)).const_mul ε
  refine hd.deriv.trans ?_
  have hw₁ := (hw (R/L,x) ht).1
  rw [first,wave] at hw₁
  have h₂ : dt (dt φ) (R/L,x) =
      dx (dx φ) (R/L,x) - dt φ (R/L,x)/(R/L) +
      weight φ (R/L,x) * (dt ψ (R/L,x)^2 - dx ψ (R/L,x)^2) := by
    dsimp only at hw₁
    linarith
  rw [h.scale_eq hε hL hR hφ,residual,density,h₂]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Gowdy.energy]
  field_simp
  ring

theorem Slice.residual_rate (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (hφ : Smooth2 φ) (hψ : Regular ψ) (hγ : Regular γ)
    (hw : Waves φ ψ) (hs : Spatial φ ψ γ) (hf : Periodic φ) :
    total (dt (integrand ε φ γ)) (R/L) 0 =
      -deriv (energyAt ε R d j) (log L) + 2*π * (ε * residual φ ψ γ (R/L,0)) := by
  have ht := div_pos hR hL
  have hc : Continuous (fun x => dx (dx φ) (R/L,x)) := space_cont hφ.first_x.dx_cont ht
  have hx := hf.space hφ.regular _ ht 0
  rw [zero_add] at hx
  have hz : (∫ x in 0..2*π, dx (dx φ) (R/L,x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => dx φ (R/L,x))
      (fun x _ => hφ.regular.xx (R/L,x) ht) (hc.intervalIntegrable _ _),hx,sub_self]
  have he (x : ℝ) : dt (integrand ε φ γ) (R/L,x) =
      -ε * scaleSlope L R d j x + ε*(R/L) * dx (dx φ) (R/L,x) +
        ε * residual φ ψ γ (R/L,0) := by
    rw [h.local_rate hε hL hR hφ.regular hγ hw,
      residual_const hφ.regular hψ hγ hw hs ht x 0]
  have h₁ := (continuous_const (y := -ε)).mul (scale_cont L R d j)
  have h₂ := (continuous_const (y := ε*(R/L))).mul hc
  rw [total,zero_add,(scale_rate hL hR ε d j).deriv]
  simp_rw [he]
  rw [intervalIntegral.integral_add ((h₁.add h₂).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    hz,mul_zero,add_zero,neg_mul,sub_zero,smul_eq_mul]

theorem Slice.scale_residual (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (hφ : Smooth2 φ) (hψ : Regular ψ) (hγ : Smooth2 γ)
    (hw : Waves φ ψ) (hs : Spatial φ ψ γ) (hf : Periodic φ) :
    HasDerivAt (piAt ε L φ γ)
      (-deriv (energyAt ε R d j) (log L) + 2*π * (ε * residual φ ψ γ (R/L,0))) R := by
  have hc := (ArealReduction.total_rate (ArealReduction.pi_smooth hφ hγ ε)
    (div_pos hR hL)).comp R ((hasDerivAt_id' R).div_const L)
  have ht := hc.const_mul L
  rw [h.residual_rate hε hL hR hφ hψ hγ.regular hw hs hf] at ht
  convert ht using 1
  field_simp

theorem Slice.time_iff (h : Slice ε L R φ ψ d j) (hε : ε^2 = 1)
    (hL : 0 < L) (hR : 0 < R) (hφ : Smooth2 φ) (hψ : Regular ψ) (hγ : Smooth2 γ)
    (hw : Waves φ ψ) (hs : Spatial φ ψ γ) (hf : Periodic φ) :
    HasDerivAt (piAt ε L φ γ) (-deriv (energyAt ε R d j) (log L)) R ↔
      ∀ x, dt γ (R/L,x) = density φ ψ (R/L,x) := by
  have hr := h.scale_residual hε hL hR hφ hψ hγ hw hs hf
  constructor
  · intro hb x
    have hu := hr.unique hb
    have hn : ε ≠ 0 := fun e => by simp [e] at hε
    rw [add_eq_left] at hu
    have h₀ := (mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left
      (by positivity))).resolve_left hn
    apply sub_eq_zero.mp
    exact (residual_const hφ.regular hψ hγ.regular hw hs (div_pos hR hL) x 0).trans h₀
  · intro ht
    rw [residual,ht 0,sub_self,mul_zero,mul_zero,add_zero] at hr
    exact hr

#print axioms Slice.local_rate
#print axioms Slice.residual_rate
#print axioms Slice.scale_residual
#print axioms Slice.time_iff
end ADM.Gowdy.Cross.Canonical
