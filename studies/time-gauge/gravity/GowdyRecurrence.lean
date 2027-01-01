import GowdyUVBound
import Mathlib.Topology.Sequences

/-! # Recurrence of any single phase on positive integer frequencies -/
noncomputable section
namespace ADM.Gowdy.Signal
open Real UV Filter Set
open scoped Topology
set_option maxHeartbeats 900000

theorem recurrent (θ : ℝ) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun n => cos (freq (j n) * θ)) atTop (𝓝 1) := by
  let f := fun n : ℕ => (cos ((n:ℝ)*θ),sin ((n:ℝ)*θ))
  have hs : IsCompact ((Icc (-1:ℝ) 1) ×ˢ (Icc (-1:ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,_,g,hg,ht⟩ := hs.tendsto_subseq (x := f) (fun n =>
    ⟨⟨neg_one_le_cos _,cos_le_one _⟩,⟨neg_one_le_sin _,sin_le_one _⟩⟩)
  let l := fun n : ℕ => n+1+n
  let j := fun n => g (l n)-g n-1
  have hl : Tendsto l atTop atTop :=
    tendsto_atTop_mono (by intro n; dsimp [l]; omega) tendsto_id
  have hj (n : ℕ) : n+1+g n ≤ g (l n) := hg.add_le_nat _ _
  have hj' : Tendsto j atTop atTop :=
    tendsto_atTop_mono (by intro n; have := hj n; dsimp [j]; omega) tendsto_id
  have h₁ := (continuous_fst.tendsto p).comp ht
  have h₂ := (continuous_snd.tendsto p).comp ht
  have hp : p.1*p.1+p.2*p.2 = 1 := by
    have h := (h₁.mul h₁).add (h₂.mul h₂)
    have he : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (p.1*p.1+p.2*p.2)) := by
      refine h.congr fun n => ?_
      simp only [Function.comp_apply,f,← sq,cos_sq_add_sin_sq]
    exact tendsto_nhds_unique he tendsto_const_nhds
  refine ⟨j,hj',?_⟩
  rw [← hp]
  refine (((h₁.comp hl).mul h₁).add ((h₂.comp hl).mul h₂)).congr fun n => ?_
  have h1 := hj n
  have hfreq : freq (j n) = (g (l n):ℝ) - (g n:ℝ) := by
    have h : j n + 1 + g n = g (l n) := by unfold j; omega
    rw [freq,eq_sub_iff_add_eq]
    exact_mod_cast h
  simp only [Function.comp_apply,f,hfreq,sub_mul,cos_sub]

#print axioms recurrent
end ADM.Gowdy.Signal
