import GowdyCrossSmoothInitial

/-! # Joint C¹ regularity from continuous partial derivatives on an open strip

In moving spatial coordinates the characteristic derivative is a partial
derivative. A two-segment estimate gives differentiability in both variables.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter Set Real
open scoped Topology
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

open Asymptotics

variable {A B F : Field} {l r : ℝ}

private def differential (A B : Field) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  A p • ContinuousLinearMap.fst ℝ ℝ ℝ + B p • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem nearby {p : ℝ × ℝ} (h : ContinuousAt F p) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 p, ∀ t ∈ uIcc p.1 q.1, ∀ x ∈ uIcc p.2 q.2,
      |F (t,x)-F p| ≤ c := by
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.mp h c hc
  refine Metric.eventually_nhds_iff.mpr ⟨δ,hδ,?_⟩
  intro q hq t ht x hx
  rw [← Real.dist_eq]
  refine (hc' (lt_of_le_of_lt ?_ hq)).le
  simp only [Prod.dist_eq,Real.dist_eq]
  exact max_le_max (abs_sub_left_of_mem_uIcc ht) (abs_sub_left_of_mem_uIcc hx)

private theorem rectangular_derivative
    (ha : ContinuousOn A (Ioo l r ×ˢ univ)) (hb : ContinuousOn B (Ioo l r ×ˢ univ))
    (ht : ∀ t x, t ∈ Ioo l r → HasDerivAt (fun s => F (s,x)) (A (t,x)) t)
    (hx : ∀ t x, t ∈ Ioo l r → HasDerivAt (fun y => F (t,y)) (B (t,x)) x)
    (p : ℝ × ℝ) (hp : p ∈ Ioo l r ×ˢ univ) : HasFDerivAt F (differential A B p) p := by
  have hN := (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO,isLittleO_iff]
  intro c hc
  filter_upwards [hN,nearby (ha.continuousAt hN) (half_pos hc),
    nearby (hb.continuousAt hN) (half_pos hc)] with q hq hta hxb
  change ‖F q - F p - differential A B p (q-p)‖ ≤ c * ‖q-p‖
  have hmem : uIcc p.1 q.1 ⊆ Ioo l r := by
    intro y hy
    exact ⟨(lt_min hp.1.1 hq.1.1).trans_le hy.1,hy.2.trans_lt (max_lt hp.1.2 hq.1.2)⟩
  have he₁ := segment_error (f := fun t => F (t,q.2)) (g := fun t => A (t,q.2))
    (a := p.1) (b := q.1) (D := A p) (c := c/2)
    (fun t h => ht t q.2 (hmem h)) (fun t h => hta t h q.2 right_mem_uIcc)
  have he₂ := segment_error (f := fun x => F (p.1,x)) (g := fun x => B (p.1,x))
    (a := p.2) (b := q.2) (D := B p) (c := c/2)
    (fun x _ => hx p.1 x hp.1) (fun x h => hxb p.1 left_mem_uIcc x h)
  have h₁ : |q.1-p.1| ≤ ‖q-p‖ := by
    simpa only [Real.norm_eq_abs,Prod.fst_sub] using norm_fst_le (q-p)
  have h₂ : |q.2-p.2| ≤ ‖q-p‖ := by
    simpa only [Real.norm_eq_abs,Prod.snd_sub] using norm_snd_le (q-p)
  have hsum := abs_add_le (F q - F (p.1,q.2) - (q.1-p.1)*A p)
    (F (p.1,q.2) - F p - (q.2-p.2)*B p)
  rw [Real.norm_eq_abs]
  have he : F q - F p - differential A B p (q-p) =
      (F q - F (p.1,q.2) - (q.1-p.1)*A p) + (F (p.1,q.2) - F p - (q.2-p.2)*B p) := by
    change F q - F p - (A p * (q.1-p.1) + B p * (q.2-p.2)) = _
    ring
  rw [he]
  refine hsum.trans ((add_le_add he₁ he₂).trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (half_pos hc).le)
    (mul_le_mul_of_nonneg_left h₂ (half_pos hc).le)).trans_eq (by ring)

theorem rectangular_smooth
    (ha : ContinuousOn A (Ioo l r ×ˢ univ)) (hb : ContinuousOn B (Ioo l r ×ˢ univ))
    (ht : ∀ t x, t ∈ Ioo l r → HasDerivAt (fun s => F (s,x)) (A (t,x)) t)
    (hx : ∀ t x, t ∈ Ioo l r → HasDerivAt (fun y => F (t,y)) (B (t,x)) x)
    (p : ℝ × ℝ) (hp : p.1 ∈ Ioo l r) : ContDiffAt ℝ 1 F p := by
  have hN : Ioo l r ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩
  have hD : ContinuousOn (differential A B) (Ioo l r ×ˢ univ) :=
    (ha.smul continuousOn_const).add (hb.smul continuousOn_const)
  have h := (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (x := p) (f := F) (n := 0)).mpr
    ⟨differential A B, ⟨_,hN,rectangular_derivative ha hb ht hx⟩,
      by simpa using (contDiffOn_zero.mpr hD).contDiffAt hN⟩
  simpa using h

/-- Recover joint regularity from one tilted and one horizontal derivative. -/
theorem characteristic_smooth (v : ℝ)
    (ha : ContinuousOn A (Ioo l r ×ˢ univ)) (hb : ContinuousOn B (Ioo l r ×ˢ univ))
    (ht : ∀ t x, t ∈ Ioo l r →
      HasDerivAt (fun s => F (s,x+v*(s-t))) (A (t,x)) t)
    (hx : ∀ t x, t ∈ Ioo l r → HasDerivAt (fun y => F (t,y)) (B (t,x)) x)
    (p : ℝ × ℝ) (hp : p.1 ∈ Ioo l r) : ContDiffAt ℝ 1 F p := by
  let g : ℝ × ℝ → ℝ × ℝ := fun q => (q.1,q.2+v*q.1)
  let j : ℝ × ℝ → ℝ × ℝ := fun q => (q.1,q.2-v*q.1)
  have hg : Continuous g := by unfold g; fun_prop
  have hmap : MapsTo g (Ioo l r ×ˢ (univ : Set ℝ)) (Ioo l r ×ˢ univ) :=
    fun _ h => ⟨h.1,mem_univ _⟩
  have hj : ContDiffAt ℝ 1 j p := by unfold j; fun_prop
  have hfg : ContDiffAt ℝ 1 (F ∘ g) (j p) := by
    refine rectangular_smooth (ha.comp hg.continuousOn hmap)
      (hb.comp hg.continuousOn hmap) ?_ ?_ (j p) hp
    · intro t x h
      refine (ht t (x+v*t) h).congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
      change F (b,x+v*b) = F (b,x+v*t+v*(b-t))
      rw [show x+v*t+v*(b-t) = x+v*b by ring]
    intro t x h
    have k := (hx t (x+v*t) h).comp x ((hasDerivAt_id' x).add_const (v*t))
    rw [mul_one] at k
    exact k
  have he : (F ∘ g) ∘ j = F := by funext q; simp [g,j]
  exact he ▸ hfg.comp p hj

#print axioms rectangular_smooth
#print axioms characteristic_smooth

end ADM.Gowdy.Cross.Char
