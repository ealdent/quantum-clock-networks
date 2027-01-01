import GowdySingleRing
import GowdySpectrumDomain

/-! # Exact circular occupation law of one launch ring -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Beam (circumference)
open Operator.Spectrum

theorem circular_gram (x : H₂) :
    HasSum (fun j => ‖⟪Circular.state j,x⟫_ℂ‖^2) (‖x‖^2) := by
  let M := Submodule.span ℂ (Set.range Circular.state)
  have hd : ⊤ ≤ M.topologicalClosure := by
    intro y _
    refine Circular.total.induction (fun z => z ∈ M.topologicalClosure)
      M.isClosed_topologicalClosure M.topologicalClosure.zero_mem
      (fun _ _ => M.topologicalClosure.add_mem) (fun c _ => M.topologicalClosure.smul_mem c)
      (fun j => M.le_topologicalClosure (Submodule.subset_span ⟨j,rfl⟩)) y
  have h := Coordinates.norm_sq (HilbertBasis.mk Circular.orthonormal hd) x
  rw [HilbertBasis.coe_mk] at h
  exact h

theorem ring_unbalanced (r : ℝ) (j : ℕ × ℕ) (hne : j.1 ≠ j.2) :
    ⟪Circular.state j, ringState r⟫_ℂ = 0 := by
  have h : Circular.charge j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hne)
  let θ := Real.pi / Circular.charge j
  have hp : phase (Circular.charge j * θ) = -1 := by
    rw [show Circular.charge j * θ = Real.pi by dsimp [θ]; field_simp,
      phase, Complex.exp_pi_mul_I]
  have e := (R θ).inner_map_map (Circular.state j) (ringState r)
  rw [ring_fixed,Circular.rotate,hp,inner_smul_left,map_neg,map_one,neg_one_mul] at e
  linear_combination -e / 2

def pairMass (r : ℝ) (n : ℕ) : ℝ := ‖⟪Circular.state (n,n),ringState r⟫_ℂ‖^2

theorem pairMass_sum {r : ℝ} (hr : 1 ≤ r) : HasSum (pairMass r) 1 := by
  have h := circular_gram (ringState r)
  rw [ring_unit hr,one_pow] at h
  have hi : Function.Injective (fun n : ℕ => (n,n)) := fun _ _ e => (Prod.mk.inj e).1
  refine (hi.hasSum_iff ?_).mpr h
  intro j hj
  rw [ring_unbalanced r j (fun e => hj ⟨j.1,Prod.ext rfl e⟩),norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem ring_coefficient (r : ℝ) (n : ℕ) :
    ⟪Circular.state (n,n),ringState r⟫_ℂ =
      (‖radial r‖⁻¹:ℂ) * circumference * ⟪Circular.state (n,n),coherent (axis r)⟫_ℂ := by
  rw [ringState,←Complex.coe_smul,inner_smul_right,Complex.ofReal_inv,mul_assoc]
  congr 1
  let L := innerSL ℂ (Circular.state (n,n))
  change L (∫ θ in (0:ℝ)..circumference, orbit r θ) = _
  rw [← L.intervalIntegral_comp_comm ((orbit_cont r).intervalIntegrable _ _)]
  change (∫ θ in (0:ℝ)..circumference, ⟪Circular.state (n,n),orbit r θ⟫_ℂ) = _
  simp only [orbit,R_coherent,Circular.rotation_coefficient,Circular.charge,sub_self,zero_mul,
    phase_zero,one_mul,intervalIntegral.integral_const,sub_zero,Complex.real_smul]

#print axioms pairMass_sum
#print axioms ring_coefficient

/-- Both polar amplitudes are equal on a pure first-momentum launch. -/
theorem pair_axis (r : ℝ) :
    fstZ (Circular.polar (axis r)) * sndZ (Circular.polar (axis r)) = -(r:ℂ)^2/2 := by
  have ha : 2 * (Circular.a:ℂ)^2 = 1 := by exact_mod_cast Circular.a_sq
  rw [Circular.first,Circular.second]
  simp only [fstZ,sndZ,axis,label,Complex.ofReal_zero,zero_mul,add_zero,zero_add,
    mul_zero,sub_zero]
  linear_combination (Circular.a:ℂ)^2 * (r:ℂ)^2 * Complex.I_sq - (r:ℂ)^2/2 * ha

theorem factor_step (n : ℕ) :
    (n+1:ℂ) * ((Ladder.factor (n+1):ℂ) * Ladder.factor (n+1)) =
      (Ladder.factor n:ℂ) * Ladder.factor n / 2 := by
  suffices h : (n+1:ℝ) * (Ladder.factor (n+1))^2 = (Ladder.factor n)^2 / 2 by
    rw [←sq,←sq]
    exact_mod_cast h
  rw [Ladder.factor_sq,Ladder.factor_sq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    pow_succ]
  have hp : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp

theorem pair_step (r : ℝ) (n : ℕ) :
    (n+1:ℂ) * ⟪Circular.state (n+1,n+1),ringState r⟫_ℂ =
      (-(r:ℂ)^2/4) * ⟪Circular.state (n,n),ringState r⟫_ℂ := by
  rw [ring_coefficient,ring_coefficient,Circular.coefficient,Circular.coefficient]
  simp only [←mul_pow,pair_axis]
  rw [pow_succ (-(r:ℂ)^2/2) n]
  linear_combination (‖radial r‖⁻¹:ℂ) * circumference * (-(r:ℂ)^2/2)^n *
    (-(r:ℂ)^2/2) * ⟪vacuum₂,coherent (axis r)⟫_ℂ * factor_step n

theorem pairMass_step (r : ℝ) (n : ℕ) :
    (n+1:ℝ)^2 * pairMass r (n+1) = (r^2/4)^2 * pairMass r n := by
  have e := congrArg (fun z : ℂ => ‖z‖^2) (pair_step r n)
  have hn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    rw [← Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [norm_mul,hn,mul_pow,norm_div,norm_neg,norm_pow,Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.norm_ofNat] at e
  exact e

#print axioms pairMass_step

end ADM.Gowdy.Single
