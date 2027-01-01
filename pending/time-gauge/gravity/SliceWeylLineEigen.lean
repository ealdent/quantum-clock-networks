import SliceWeylLineVanish

/-! # The nonvanishing coefficient of a superposition of two energy eigenvectors -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Line
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

theorem eigen_limit {x y : Space} {a b : ℝ}
    (hx : ∀ t : ℝ, flow t x = phase (-(a*t)) • x)
    (hy : ∀ t : ℝ, flow t y = phase (-(b*t)) • y)
    (freq : ℝ) (A : Pair.Op Space) :
    Tendsto (coefficient freq A x y) atTop
      (𝓝 (if freq+a-b = 0 then ⟪x,A y⟫_ℂ else 0)) := by
  split
  · rename_i h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [eigen_formula hx hy,h]
    simp only [zero_mul,Particles.phase_zero,one_mul,intervalIntegral.integral_const,
      sub_zero,Complex.real_smul,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hT.ne')]
  · rename_i h
    exact (oscillation_limit h ⟪x,A y⟫_ℂ).congr fun T => (eigen_formula hx hy freq A T).symm

theorem pair_limit {x y : Space} {a b : ℝ}
    (hx : ∀ t : ℝ, flow t x = phase (-(a*t)) • x)
    (hy : ∀ t : ℝ, flow t y = phase (-(b*t)) • y)
    {freq : ℝ} (hf : freq ≠ 0) (he : freq = b-a) (A : Pair.Op Space) :
    Tendsto (coefficient freq A (x+y) (x+y)) atTop (𝓝 ⟪x,A y⟫_ℂ) := by
  have hl := ((eigen_limit hx hx freq A).add (eigen_limit hx hy freq A)).add
    ((eigen_limit hy hx freq A).add (eigen_limit hy hy freq A))
  rw [if_neg (show freq+a-a ≠ 0 by rwa [add_sub_cancel_right]),
    if_pos (show freq+a-b = 0 by linarith),
    if_neg (show freq+b-a ≠ 0 by intro h; apply hf; linarith),
    if_neg (show freq+b-b ≠ 0 by rwa [add_sub_cancel_right]),
    zero_add,zero_add,add_zero] at hl
  refine hl.congr fun T => ?_
  rw [add_left,add_right,add_right]

/-- A unit occupation ket in the actual radiative subspace. -/
def atom (μ : Occ) (hm : ¬HasZero μ) : Space := ⟨j (Particles.ket μ),ket_mem hm⟩

theorem atom_inner {μ ν : Occ} {hm : ¬HasZero μ} {hn : ¬HasZero ν} :
    ⟪atom μ hm,atom ν hn⟫_ℂ = if μ = ν then 1 else 0 := by
  change ⟪Quantum.AntiWick.basis Momentum μ,j (Particles.ket ν)⟫_ℂ = _
  rw [Quantum.AntiWick.basis_left,Particles.ket_coeff]

theorem atom_flow {μ : Occ} (hm : ¬HasZero μ) (t : ℝ) :
    flow t (atom μ hm) = phase (-(total μ*t)) • atom μ hm := by
  apply incl.injective
  apply lp.ext
  funext ν
  rw [flow_apply,evolution_coeff,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change _ * j (Particles.ket μ) ν = _ * j (Particles.ket μ) ν
  rw [Particles.ket_coeff]
  split
  · subst ν; rfl
  · simp

theorem atom_neutral {μ : Occ} (hm : ¬HasZero μ) (hq : charge μ = 0) :
    toAmbient (atom μ hm) ∈ neutral := by
  rw [ambient_neutral_iff]
  intro d
  apply incl.injective
  apply lp.ext
  funext ν
  rw [spatial_apply,space_entry]
  change _ * j (Particles.ket μ) ν = j (Particles.ket μ) ν
  rw [Particles.ket_coeff]
  split
  · subst ν
    rw [hq,show angle 0 d = 0 by simp [angle],Particles.phase_zero,one_mul]
  · rw [mul_zero]

#print axioms eigen_limit
#print axioms pair_limit
#print axioms atom_neutral
#print axioms atom_flow
end ADM.Slice.Tidal.Fock.Line
