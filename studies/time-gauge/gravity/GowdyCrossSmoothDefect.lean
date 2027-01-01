import GowdyCrossLipschitz

/-! # Quadratic defect for a translated characteristic solution

Compare the exact translate directly to u+h v. Since v is bounded on a
compact strip, both inputs of the Lipschitz estimate stay in one fixed
ball for |h| ≤ 1. The only forcing left over is quadratic in h.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter Set Real
open scoped Topology
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

variable {u v : Bundle} {l r s U V h : ℝ}

def translateX (h : ℝ) (u : Bundle) : Bundle := fun i p => u i (p.1,p.2+h)

theorem Solves.translateX (hu : Solves u l r) (h : ℝ) :
    Solves (translateX h u) l r where
  cont i := (hu.cont i).comp
    (show ContinuousOn (fun p : ℝ × ℝ => (p.1,p.2+h)) (Icc l r ×ˢ univ)
      from (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn)
    (fun _ hp => ⟨hp.1,mem_univ _⟩)
  periodic i t ht x := by
    change u i (t,x+2*π+h) = u i (t,x+h)
    rw [add_right_comm]
    exact hu.periodic i t ht (x+h)
  advect i t x ht := by
    change HasDerivWithinAt (fun b => u i (b,x+speed i.1*(b-t)+h))
      (force t (value u t (x+h)) i) (Icc l r) t
    simp_rw [add_right_comm x _ h]
    exact hu.advect i t (x+h) ht

theorem quadratic_remainder (u v : Bundle) (h t x : ℝ) (i : Face) :
    source (u + h • v) i (t,x) - source u i (t,x) - h*variation u v i (t,x) =
      h^2 * (if i.2 then v (i.1,false) (t,x)*v (!i.1,false) (t,x)
        else -v (i.1,true) (t,x)*v (!i.1,false) (t,x)) := by
  simp only [source,force,value,variation,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split <;> ring

private theorem remainder_bound {t x : ℝ} (hv : ∀ j, |v j (t,x)| ≤ V) (i : Face) :
    |source (u + h • v) i (t,x) - source u i (t,x) - h*variation u v i (t,x)| ≤ h^2 * V^2 := by
  rw [quadratic_remainder,abs_mul,abs_of_nonneg (sq_nonneg h),sq V]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hV := (abs_nonneg _).trans (hv i)
  split
  · rw [abs_mul]
    exact mul_le_mul (hv _) (hv _) (abs_nonneg _) hV
  rw [abs_mul,abs_neg]
  exact mul_le_mul (hv _) (hv _) (abs_nonneg _) hV

private theorem source_difference (hl : 0 < l) (hV : 0 ≤ V) (hh : |h| ≤ 1)
    (hu : BoundedBy u l r U) (hv : BoundedBy v l r V) (i : Face) (t x A : ℝ)
    (ht : t ∈ Icc l r) (he : ∀ j, |(translateX h u - u - h • v) j (t,x)| ≤ A) :
    |(source (translateX h u) - source u - h • variation u v) i (t,x)| ≤
      rate l (U+V)*A + h^2 * V^2 := by
  have h₁ (j : Face) : |translateX h u j (t,x)| ≤ U+V :=
    (hu j t (x+h) ht).trans (le_add_of_nonneg_right hV)
  have h₂ (j : Face) : |(u+h • v) j (t,x)| ≤ U+V := by
    change |u j (t,x) + h*v j (t,x)| ≤ U+V
    refine (abs_add_le _ _).trans (add_le_add (hu j t x ht) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh).trans (hv j t x ht)
  have h₃ (j : Face) : |translateX h u j (t,x) - (u+h • v) j (t,x)| ≤ A := by
    rw [Pi.add_apply,Pi.add_apply,←sub_sub]
    exact he j
  have h₄ := source_lipschitz hl ht.1 h₁ h₂ h₃ i
  have h₅ := remainder_bound (u := u) (h := h) (fun j => hv j t x ht) i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [show source (translateX h u) i (t,x) - source u i (t,x) - h * variation u v i (t,x) =
    (source (translateX h u) i (t,x) - source (u+h • v) i (t,x)) +
    (source (u+h • v) i (t,x) - source u i (t,x) - h * variation u v i (t,x)) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₄ h₅)

private theorem scaled_strip (hv : OnStrip v l r) (h : ℝ) : OnStrip (h • v) l r where
  cont i := continuousOn_const.mul (hv.cont i)
  periodic i t ht x := congrArg (h * ·) (hv.periodic i t ht x)

private theorem scaled_along (hv : Along v (variation u v) l r) (h : ℝ) :
    Along (h • v) (h • variation u v) l r :=
  fun i t x ht => (hv i t x ht).const_mul h

theorem translation_error (stab : Stability) (hl : 0 < l) (hs : s ∈ Icc l r)
    (hu : Solves u l r) (hv : OnStrip v l r) (hd : Along v (variation u v) l r) :
    ∃ C V : ℝ, 0 < C ∧ 0 ≤ V ∧ ∀ h B : ℝ, |h| ≤ 1 → 0 ≤ B →
      (∀ i x, |u i (s,x+h) - u i (s,x) - h * v i (s,x)| ≤ B) →
      BoundedBy (translateX h u - u - h • v) l r (C * (B + h^2 * V^2)) := by
  obtain ⟨U,hU,hu'⟩ := hu.strip.bounded
  obtain ⟨V,hV,hv'⟩ := hv.bounded
  obtain ⟨C,hC,hh⟩ := stab l r (rate l (U+V)) hl (hs.1.trans hs.2)
    (rate_pos hl (add_nonneg hU hV)).le
  refine ⟨C,V,hC,hV,?_⟩
  intro h B h1 hB he
  have ht := hu.translateX h
  exact hh hs hB (by positivity)
    ((ht.strip.sub hu.strip).sub (scaled_strip hv h))
    ((ht.along.sub hu.along).sub (scaled_along hd h)) he
    (source_difference hl hV h1 hu' hv')

#print axioms translateX
#print axioms Solves.translateX
#print axioms quadratic_remainder
#print axioms translation_error

end ADM.Gowdy.Cross.Char
