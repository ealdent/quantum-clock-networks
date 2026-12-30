import GowdySingleEqual

/-! # Comparing short intervals near two different equal-area pairs

The sign of d² + C b² − 1 separates the two boxes except at zero delay.
This avoids dividing by a displacement that vanishes on the diagonal.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

namespace Near
open Set

def tilt (C : ℝ) (x : Pair) := d x ^ 2 + C * b x ^ 2

theorem tilt_factor (B : Box) {x : Pair} (hx : x ∈ B.region)
    (C : ℝ) (hn : x.1 ≠ x.2) :
    ∃ t ∈ Ioo B.l B.h, ∃ J : ℝ, 0 < J ∧
      tilt C x - 1 = (C - (1 + excess (freq 0) t))*J := by
  let x₀ := (x.1,x.1)
  let Δ := x.2 - x.1
  let w := line x₀ x
  let F := fun r => tilt C (w r)
  let G := fun r => (C - μ (w r))*(2 * freq 0 * d (w r) * b (w r) * Δ)
  have hs : 0 < x.1 := (B.pos x hx).1
  have hmem (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : w r ∈ B.region :=
    B.convex.add_smul_sub_mem (show x₀ ∈ B.region from ⟨hx.1,hx.1⟩) hx hr
  have hder (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : HasDerivAt F (G r) r := by
    obtain ⟨hb,hd⟩ := column_deriv 0 x₀ x r (B.pos _ (hmem r hr))
    have h := (hd.pow 2).add ((hb.pow 2).const_mul C)
    convert h using 1
    simp only [G,μ,b,d,w,Δ,x₀,sub_self,mul_zero,sub_zero]
    norm_num
    ring
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => hder x (Ioo_subset_Icc_self hx))
  have hm := hmem r (Ioo_subset_Icc_self hr)
  have hd := (B.regular _ hm).2.2
  obtain ⟨L,hL,hb⟩ := B.b_factor hm
  have hΔ : 0 < Δ^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn.symm)
  have hh : (w r).2 - (w r).1 = r*Δ := by simp [w,line,x₀,Δ]
  have ht : 0 < 2*freq 0*d (w r)*b (w r)*Δ := by
    have hk := freq_pos 0
    rw [hb,hh,show 2*freq 0*d (w r)*(L*(r*Δ))*Δ = 2*freq 0*d (w r)*L*r*Δ^2 by ring]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) hd) hL) hr.1) hΔ
  refine ⟨_,hm.2,_,ht,?_⟩
  have h0 : F 0 = 1 := by
    simp [F,tilt,w,line_zero,x₀,(initial hs).2.1,(initial hs).2.2.2]
  have h1 : F 1 = tilt C x := by rw [show F 1 = tilt C (line x₀ x 1) by rfl,line_one]
  rw [h1,h0,sub_zero,div_one] at he
  exact he.symm

theorem tilt_uniform {s : ℝ} (hs : 0 < s) {C : ℝ} {R : ℝ → Prop}
    (hR : ∀ᶠ t : ℝ in 𝓝 s, R t) :
    ∀ᶠ z : Point in 𝓝 (⟨s,hs⟩,⟨s,hs⟩),
      z.1 = z.2 ∧ tilt C (areas z) = 1 ∨
        ∃ t : ℝ, R t ∧ ∃ J : ℝ, 0 < J ∧ tilt C (areas z) - 1 =
          (C - (1+excess (freq 0) t))*J := by
  obtain ⟨B,hB⟩ := exists_box hs
  obtain ⟨l,h,⟨hl,hh⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (show Ioo B.l B.h ∈ 𝓝 s from Ioo_mem_nhds
      (mem_of_mem_nhds hB).1.1 (mem_of_mem_nhds hB).1.2) (eventually_iff.mp hR))
  let D : Box := ⟨l,h,fun x hx => B.regular x ⟨(hsub hx.1).1,(hsub hx.2).1⟩⟩
  have hh' : D.region ∈ 𝓝 (s,s) := prod_mem_nhds (Ioo_mem_nhds hl hh) (Ioo_mem_nhds hl hh)
  have he : ∀ᶠ z : Point in 𝓝 (⟨s,hs⟩,⟨s,hs⟩), areas z ∈ D.region :=
    (areas_cont.tendsto _).eventually (eventually_mem_set.mpr hh')
  filter_upwards [he] with z hz
  by_cases e : (areas z).1 = (areas z).2
  · refine Or.inl ⟨Subtype.ext e,?_⟩
    have hr := initial z.2.property
    change d (z.1.val,z.2.val) ^ 2 + C * b (z.1.val,z.2.val)^2 = 1
    rw [show z.1.val = z.2.val from e,hr.2.1,hr.2.2.2]
    ring
  obtain ⟨t,ht,ha⟩ := tilt_factor D hz C e
  exact Or.inr ⟨t,(hsub ht).2,ha⟩
end Near

#print axioms Near.tilt_factor
#print axioms Near.tilt_uniform

end ADM.Gowdy.Single
