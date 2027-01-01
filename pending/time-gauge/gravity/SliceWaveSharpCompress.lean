import SliceWaveSharpNeutral

/-! # Exact compression to the zero oscillator, keeping all neutral spectators -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

open scoped InnerProduct
open ContinuousLinearMap
variable {δ : ℝ} {x : D}

def oscillator (t : ℝ) : Op := trunc {0} (fun _ => zeroAmp t)

theorem oscillator_eq (t : ℝ) :
    oscillator t = zeroAmp t • raise 0 + conj (zeroAmp t) • lower 0 := by
  simp [oscillator,trunc,birth,death]

theorem oscillator_sym (r : ℝ) (x y : D) :
    ⟪j (oscillator r x),j y⟫_ℂ = ⟪j x,j (oscillator r y)⟫_ℂ := sym _ _ _ _

theorem oscillator_comm (r t : ℝ) :
    oscillator r * oscillator t - oscillator t * oscillator r =
      (Complex.I * (Real.sin (t-r):ℂ)) • (1:Op) := by
  rw [oscillator,oscillator,finite_comm,Finset.sum_singleton,skew,link,link,skew_zero_mode]

theorem oscillator_form (r t : ℝ) (x y : D) :
    ⟪j (oscillator r x),j (oscillator t y)⟫_ℂ -
      ⟪j (oscillator t x),j (oscillator r y)⟫_ℂ =
        (Complex.I * (Real.sin (t-r):ℂ)) * ⟪j x,j y⟫_ℂ := by
  rw [oscillator_sym,oscillator_sym t x,← inner_sub_right,← map_sub,← Module.End.mul_apply,
    ← Module.End.mul_apply,← LinearMap.sub_apply,oscillator_comm,LinearMap.smul_apply,
    Module.End.one_apply,map_smul,inner_smul_right]

theorem turn_fixed (h : j x ∈ neutral) (d : X) : turn (spacePhase d) x = x :=
  j.injective ((neutral_iff _).mp h d)

theorem shift (h : j x ∈ neutral) (δ t : ℝ) (d z : X) :
    space d (j (wave δ t z x)) = j (wave δ t (d+z) x) := by
  rw [space_move,turn_fixed h]

theorem oscillator_neutral (h : j x ∈ neutral) (t : ℝ) : j (oscillator t x) ∈ neutral := by
  rw [oscillator_eq,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    map_add,map_smul,map_smul]
  apply neutral.add_mem
  · apply neutral.smul_mem
    intro μ hμ
    rw [raise_apply]
    by_cases hm : (0:Momentum) ∈ μ
    · have he : (μ.erase 0).sum = μ.sum := by
        simpa only [Multiset.sum_cons,zero_add] using congrArg Multiset.sum (Multiset.cons_erase hm)
      rw [h _ (he.trans_ne hμ),mul_zero]
    rw [Multiset.count_eq_zero_of_notMem hm,amp_zero,zero_mul]
  · apply neutral.smul_mem
    intro μ hμ
    rw [lower_apply,h _ (by rw [Multiset.sum_cons,zero_add]; exact hμ),mul_zero]

theorem charged_killed (h : j x ∈ neutral) (a : Momentum → ℂ) (k : Momentum) (hk : k ≠ 0) :
    project (term a k x) = 0 := by
  apply project_orthogonal
  intro μ hμ
  have hr : j (raise k x) μ = 0 := by
    rw [raise_apply]
    by_cases hm : k ∈ μ
    · have he : (μ.erase k).sum ≠ 0 := by
        intro he
        have ht := congrArg Multiset.sum (Multiset.cons_erase hm)
        rw [Multiset.sum_cons,he,add_zero,hμ] at ht
        exact hk ht
      rw [h _ he,mul_zero]
    rw [Multiset.count_eq_zero_of_notMem hm,amp_zero,zero_mul]
  have hl : j (lower k x) μ = 0 := by
    rw [lower_apply,h _ (by rw [Multiset.sum_cons,hμ,add_zero]; exact hk),mul_zero]
  rw [term,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,
    hr,hl,smul_zero,smul_zero,zero_add]

theorem compress (hd : 0 < δ) (hu : δ ≤ 1) (h : j x ∈ neutral) (t : ℝ) (z : X) :
    project (j (wave δ t z x)) = ⟨j (oscillator t x),oscillator_neutral h t⟩ := by
  rw [wave_eq hd hu]
  have hs := ((term_sum (amplitude_sum hd hu t z) x).hasSum.mapL project).tsum_eq
  refine hs.symm.trans ?_
  rw [tsum_eq_single 0 (fun k hk => charged_killed h _ k hk)]
  apply J.injective
  rw [show term (amplitude δ t z) 0 x = j (oscillator t x) by
    rw [term,amplitude_zero hd hu,oscillator_eq,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.smul_apply,map_add,map_smul,map_smul]]
  exact project_neutral _ (oscillator_neutral h t)

#print axioms oscillator_comm
#print axioms compress
#print axioms shift
end Particles
end ADM.Slice.WaveSharp
