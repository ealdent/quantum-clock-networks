import GowdyProductSlot

/-! # Reflection tests on the incomplete tensor product

Reflections at the reference vector fix exactly the reference line.
All one-site reflections together generate enough vectors to force a
commuting linear map that kills the reference vector to vanish on words.
Neither argument requires completeness of the one-site space. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVSchur
open Filter Set Product
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {h : Vacuum H}

omit [InnerProductSpace ℂ H] in
private theorem word_induction {P : Word h → Prop} (base : P (reference h))
    (step : ∀ f i, P (fill f i h.val) → P f) (f : Word h) : P f := by
  have main (N : ℕ) (g : Word h) (hg : ∀ i ≥ N, g.val i = h.val) : P g := by
    induction N generalizing g with
    | zero =>
      have he : g = reference h := Subtype.ext <| funext fun i => hg i (Nat.zero_le _)
      rwa [he]
    | succ n ih =>
      apply step g n
      apply ih
      intro i hi
      rcases hi.eq_or_lt with rfl|hi
      · simp [fill]
      · simp [fill,hi.ne',hg i hi]
  exact main (level f) f (after_level f)

theorem fixed_zero (x : Space h)
    (hx : ∀ i, site h i (mirror h.val) x = x)
    (hz : ⟪ket (reference h),x⟫_ℂ = 0) : x = 0 := by
  apply ext_ket
  intro f
  rw [inner_zero_right]
  refine word_induction (P := fun g => ⟪ket g,x⟫_ℂ = 0) hz ?_ f
  intro g i hg
  have he := (site h i (mirror h.val)).inner_map_map (slot g i (g.val i)) x
  rw [hx,site_slot,mirror_apply _ h.property,map_sub,map_smul,inner_sub_left,
    inner_smul_left,slot_self,slot_apply,hg,mul_zero] at he
  linear_combination -(1/2:ℂ) * he

theorem fixed_line (x : Space h) (hx : ∀ i, site h i (mirror h.val) x = x) :
    x = ⟪ket (reference h),x⟫_ℂ • ket (reference h) := by
  apply sub_eq_zero.mp
  refine fixed_zero _ (fun i => ?_) ?_
  · rw [map_sub,map_smul,hx,mirror_fixes]
  · rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,reference_norm]
    simp

/-- The orbit of the one-site reference under line reflections spans H. -/
theorem mirror_span {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (h : Vacuum H) (D : H →L[ℂ] K) (hd : D h.val = 0)
    (hm : ∀ v : H, D (mirror v h.val) = 0) (x : H) : D x = 0 := by
  have main (v : H) (hv : ⟪v,h.val⟫_ℂ ≠ 0) : D v = 0 := by
    have hn : v ≠ 0 := by rintro rfl; simp at hv
    have hr : (‖v‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)
    have he := hm v
    rw [mirror,Submodule.reflection_singleton_apply,two_smul,map_sub,map_add,map_smul,hd,
      sub_zero,← add_smul,← two_mul] at he
    exact (smul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num)
      (div_ne_zero hv (pow_ne_zero _ hr)))
  by_cases hv : ⟪x,h.val⟫_ℂ = 0
  · have he := main (x + h.val) (by rw [inner_add_left,hv,vacuum_inner,zero_add]; exact one_ne_zero)
    rwa [map_add,hd,add_zero] at he
  exact main x hv

theorem orbit_zero (A : Space h →L[ℂ] Space h)
    (hc : ∀ (i : ℕ) (v : H) x, A (site h i (mirror v) x) = site h i (mirror v) (A x))
    (hz : A (ket (reference h)) = 0) (x : Space h) : A x = 0 := by
  refine Product.induction (P := fun y => A y = 0) x (isClosed_eq A.continuous continuous_const)
    ?_ (map_zero A) ?_ ?_
  · refine word_induction (P := fun g => A (ket g) = 0) hz ?_
    intro f i hf
    have he : A (slot f i h.val) = 0 := hf
    have hm (v : H) : A (slot f i (mirror v h.val)) = 0 := by
      rw [← site_slot,hc,he,map_zero]
    have hs := mirror_span h (A.comp (slot f i)) he hm (f.val i)
    rwa [ContinuousLinearMap.comp_apply,slot_self] at hs
  · intro a b ha hb
    rw [map_add,ha,hb,add_zero]
  · intro c a ha
    rw [map_smul,ha,smul_zero]

#print axioms fixed_zero
#print axioms fixed_line
#print axioms mirror_span
#print axioms orbit_zero

end ADM.Gowdy.VolumeUVSchur
