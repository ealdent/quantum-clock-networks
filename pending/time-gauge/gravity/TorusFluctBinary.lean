import TorusFluctUnitVacuum
import TorusFluctRead

/-! # Two binary effects of one physical shear -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t h ε : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open AntiWick.Infinite (vacuum_unit End)
open Noise (linearPrice)
variable {j : Fin 5}

def yes (j : Fin 5) : Bool → End
  | false => shearMatrixUnit j 0 0
  | true => ((1/2:ℝ) • (1 : End)) + shearReadout j

theorem yes_adjoint (j : Fin 5) (b : Bool) : IsSelfAdjoint (yes j b) := by
  cases b
  · exact shearMatrixUnit_adjoint j 0 0
  change (yes j true).adjoint = yes j true
  have h : (shearReadout j).adjoint = shearReadout j := shearReadout_selfAdjoint j
  rw [yes,map_add,h]
  congr 1
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply]

theorem vacuum_outcome (j : Fin 5) (x : ↥neutral) :
    expect (yes j false) x = ‖shearMatrixUnit j 0 0 x‖^2 := by
  let P := shearMatrixUnit j 0 0
  have hd : P.adjoint * P = P := by
    rw [show P.adjoint = P from shearMatrixUnit_adjoint j 0 0]
    simp [P,shearMatrixUnit_mul]
  change (⟪x,P x⟫_ℂ).re = ‖P x‖^2
  rw [← show (⟪P x,P x⟫_ℂ).re = ‖P x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.mul_apply,hd]

theorem imaginary_outcome (j : Fin 5) (x : ↥neutral) :
    expect (yes j true) x = 1/2 * ‖x‖^2 + expect (shearReadout j) x := by
  rw [yes,expect,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,inner_add_right,← Complex.coe_smul,inner_smul_right,
    Complex.add_re,Complex.re_ofReal_mul,show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
  rfl

theorem effect (j : Fin 5) (b : Bool) (x : ↥neutral) :
    expect (yes j b) x ∈ Icc 0 (‖x‖^2) := by
  cases b
  · rw [vacuum_outcome]
    have h := (shearMatrixUnit j 0 0).le_opNorm x
    have h' := h.trans (mul_le_of_le_one_left (norm_nonneg _) (shearMatrixUnit_norm j 0 0))
    exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) h' _⟩
  rw [imaginary_outcome]
  have hb := (Complex.abs_re_le_norm ⟪x,shearReadout j x⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((shearReadout j).le_opNorm x) (norm_nonneg _)))
  rw [shearReadout_norm] at hb
  unfold expect
  constructor <;> nlinarith only [(abs_le.mp hb).1,(abs_le.mp hb).2]

def chances (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (h t : ℝ) (b : Bool) : ℝ :=
  expect (yes j b) (clockU (atPlanck β h) ρ w t vacuum)

def center (p : Bool → ℝ) := (p false, p true - 1/2)

def timeFrom (g : ℝ) (p : Bool → ℝ) := decode g (center p)

theorem chances_mem (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (h t : ℝ) (b : Bool) : chances β ρ w j h t b ∈ Icc (0:ℝ) 1 := by
  have hp := effect j b (clockU (atPlanck β h) ρ w t vacuum)
  rwa [LinearIsometryEquiv.norm_map,vacuum_unit,one_pow] at hp

theorem chances_read (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (h t : ℝ) : center (chances β ρ w j h t) =
      readPair (vacuumEntries j (atPlanck β) ρ w) h t := by
  refine Prod.ext rfl ?_
  change expect (yes j true) _ - 1/2 = _
  rw [imaginary_outcome,LinearIsometryEquiv.norm_map,vacuum_unit,one_pow,mul_one,
    add_sub_cancel_left,shearReadout_expect]
  rfl

theorem center_dist (p q : Bool → ℝ) : dist (center p) (center q) ≤ ‖p-q‖ := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  have h (i : Bool) : |p i - q i| ≤ ‖p-q‖ :=
    by simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (p-q) i
  simp only [center,sub_sub_sub_cancel_right]
  exact max_le (h false) (h true)

#print axioms chances_mem
#print axioms chances_read
#print axioms center_dist

#print axioms yes_adjoint
#print axioms vacuum_outcome
#print axioms imaginary_outcome
#print axioms effect

end ADM.Quantum.Osgood.Fluct
