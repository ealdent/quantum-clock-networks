import TorusQuadraticCoreShell

/-! Current across the boundary of a total particle cutoff. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick (basis basis_left basis_right)
open AntiWick.Infinite (AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
open ContinuousLinearMap (adjoint)
variable {x y : Space} {n N d : ℕ} {i j : AllMode} {μ : AllOcc}
namespace Essential
variable {m : ℕ} {A : Finset Site} {x' y' : Space}

def Weak (s c : ℝ) (A : Finset Site) (t : ℝ) (x x' : Space) : Prop :=
  ∀ n (v : Space), ParticleCap v n → ⟪core s c A (n+2) t v, x⟫_ℂ = ⟪v, x'⟫_ℂ

theorem Weak.test (hx : Weak s c A t x x') (hy : ParticleCap y n) (h : n+2 ≤ N) :
    ⟪core s c A N t y,x⟫_ℂ = ⟪y,x'⟫_ℂ := by
  rw [core_stable s c A t hy h,hx n y hy]

theorem Weak.unique (hx : Weak s c A t x x') (hy : Weak s c A t x y') : x' = y' := by
  have h : ‖x'-y'‖ ≤ 0 := by
    refine capped_test fun n v hv => ?_
    rw [inner_sub_right,← hx n v hv,← hy n v hv,sub_self,norm_zero,zero_mul]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem core_swap (s c : ℝ) (A : Finset Site) (N : ℕ) (t : ℝ) (x y : Space) :
    ⟪core s c A N t x,y⟫_ℂ = ⟪x,core s c A N t y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,core_sa]

theorem weak_cap (s c : ℝ) (A : Finset Site) (t : ℝ) (hx : ParticleCap x n) :
    Weak s c A t x (core s c A (n+2) t x) := by
  intro m v hv
  rw [← core_stable s c A t hv (le_max_left _ (n+2)),
    ← core_stable s c A t hx (le_max_right (m+2) _),core_swap]

private theorem left_flux (hx : Weak s c A t x x') (y : Space) (n : ℕ) :
    ⟪x',stop (n+1) y⟫_ℂ =
      ⟪stop (n+1) x,core s c A (2*(n+1)+2) t (stop (n+1) y)⟫_ℂ +
      ⟪shell (n+1) x,core s c A (2*(n+1)+2) t (shell n y)⟫_ℂ := by
  let K := core s c A (2*(n+1)+2) t
  have hp : ParticleCap (K (stop (n+1) y)) (2*(n+1)+2) := core_cap _ _ _ _ _ _
  have hq : ParticleCap (K (stop n y)) (2*(n+1)) := by
    unfold K
    rw [core_stable s c A t (stop_cap n y) (by omega)]
    exact core_cap _ _ _ _ _ _
  have ha : ⟪x',stop (n+1) y⟫_ℂ = ⟪stop (n+1+1) x,K (stop (n+1) y)⟫_ℂ := by
    rw [stop_inner,stop_fix hp (by omega),← inner_conj_symm,
      ← hx _ _ (stop_cap (n+1) y),inner_conj_symm]
  rw [ha,show shell n y = stop (n+1) y - stop n y from rfl,map_sub,
    inner_sub_right,shell_orth _ x hq,sub_zero]
  rw [shell,inner_sub_left]
  change _ = ⟪stop (n+1) x,K (stop (n+1) y)⟫_ℂ +
    (⟪stop (n+1+1) x,K (stop (n+1) y)⟫_ℂ - ⟪stop (n+1) x,K (stop (n+1) y)⟫_ℂ)
  abel

theorem flux (hx : Weak s c A t x x') (hy : Weak s c A t y y') (n : ℕ) :
    ⟪x',stop (n+1) y⟫_ℂ - ⟪stop (n+1) x,y'⟫_ℂ =
      ⟪shell (n+1) x,core s c A (2*(n+1)+2) t (shell n y)⟫_ℂ -
      ⟪core s c A (2*(n+1)+2) t (shell n x),shell (n+1) y⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (left_flux hy x n)
  rw [map_add,inner_conj_symm,inner_conj_symm,inner_conj_symm,core_swap] at h
  rw [left_flux hx y n,h]
  abel

#print axioms Weak.unique
#print axioms weak_cap
#print axioms flux
end Essential
end ADM.Quantum.Osgood.Quadratic
