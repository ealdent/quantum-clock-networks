import ConeUnique

/-!
# Characteristic locality between two area slices

The inner integral runs over an oriented triangle, including for
backwards evolution. Keeping the order of its endpoints lets us exclude
times outside the two slices even when the forward elapsed time is large.
No convergence assumptions are needed for this termwise comparison.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy
open Set Cone Cone.KG
open scoped Interval
set_option maxHeartbeats 600000

private theorem between {x y u w : ℝ} (hu : u ∈ [[y,x]]) (hw : w ∈ [[y,u]]) :
    (u-w)/2 ∈ [[0,(x-y)/2]] := by
  rcases le_total y x with h|h
  · rw [uIcc_of_le h] at hu
    rw [uIcc_of_le hu.1] at hw
    rw [uIcc_of_le (by linarith : (0:ℝ) ≤ (x-y)/2)]
    exact ⟨by linarith [hw.2], by linarith [hw.1,hu.2]⟩
  · rw [uIcc_of_ge h] at hu
    rw [uIcc_of_ge hu.2] at hw
    rw [uIcc_of_ge (by linarith : (x-y)/2 ≤ (0:ℝ))]
    exact ⟨by linarith [hw.2,hu.1], by linarith [hw.1]⟩

theorem term_local {P Q D E : Cone.Field} {a b t : ℝ}
    (hp : ∀ x y : ℝ, (x-y)/2 ∈ [[0,t]] → P (x,y) = Q (x,y))
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, D (x,y) = E (x,y))
    (n : ℕ) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (ht : (x-y)/2 ∈ [[0,t]]) : term P D n (x,y) = term Q E n (x,y) := by
  induction n generalizing x y with
  | zero => exact hd x hx y hy
  | succ n ih =>
    rw [term,term,op,op,Pi.neg_apply,Pi.neg_apply]
    apply congrArg Neg.neg
    apply intervalIntegral.integral_congr
    intro u hu
    apply intervalIntegral.integral_congr
    intro w hw
    have hu' := uIcc_subset_Icc hy hx hu
    have hw' := uIcc_subset_Icc hy hu' hw
    have ht' := uIcc_subset_Icc (left_mem_uIcc (a := 0) (b := t)) ht (between hu hw)
    exact congrArg₂ (· * ·) (hp u w ht') (ih hu' hw' ht')

theorem evolution_local {U V : ℝ × ℝ → ℝ} {g h g' h' : ℝ → ℂ} {t x : ℝ}
    (hu : ∀ p : ℝ × ℝ, p.1 ∈ [[0,t]] → U p = V p)
    (hg : EqOn g g' (Icc (x-|t|) (x+|t|)))
    (hh : EqOn h h' (Icc (x-|t|) (x+|t|))) :
    evolution 1 U g h (t,x) = evolution 1 V g' h' (t,x) := by
  have hm := null_mem 1 t x
  rw [one_mul] at hm
  apply tsum_congr
  intro n
  apply term_local (t := t) _ _ n hm.1 hm.2
  · simp only [null, one_mul, show (x+t-(x-t))/2 = t by ring]
    exact right_mem_uIcc
  · intro u w hw
    rw [coefficient, coefficient, hu (back 1 (u,w)) (by simpa [back] using hw)]
  · intro u hu w hw
    have he : (∫ r in w..u, h r) = ∫ r in w..u, h' r :=
      intervalIntegral.integral_congr (fun _ hr => hh (uIcc_subset_Icc hw hu hr))
    simp only [data,hg hu,hg hw,he]

/-- Spatial translation invariance for the regular representatives. -/
theorem evolution_period {U : ℝ × ℝ → ℝ} {g h : ℝ → ℂ} {d : ℝ}
    (hu : ContDiff ℝ 1 U) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h)
    (pu : ∀ p : ℝ × ℝ, U (p.1,p.2+d) = U p)
    (pg : Function.Periodic g d) (ph : Function.Periodic h d) :
    (fun p : ℝ × ℝ => evolution 1 U g h (p.1,p.2+d)) = evolution 1 U g h := by
  let f := evolution 1 U g h
  let τ := fun p : ℝ × ℝ => (p.1,p.2+d)
  have hf := evolution_c2 1 hu hg hh
  have hx : KG.dx (f ∘ τ) = KG.dx f ∘ τ := by
    funext p
    have he := (has_dx hf p.1 (p.2+d)).scomp p.2 ((hasDerivAt_id' p.2).add_const d)
    simpa only [KG.dx, Function.comp_def, τ, f, one_smul] using he.deriv
  have hxx : KG.dx (KG.dx (f ∘ τ)) = KG.dx (KG.dx f) ∘ τ := by
    rw [hx]
    funext p
    have he := (has_dxx hf p.1 (p.2+d)).scomp p.2 ((hasDerivAt_id' p.2).add_const d)
    simpa only [KG.dx, Function.comp_def, τ, f, one_smul] using he.deriv
  change f ∘ τ = _
  refine evolution_unique (f := f ∘ τ) one_ne_zero hu hg hh
    (hf.comp (by unfold τ; fun_prop)) ?_ ?_ ?_
  · intro p
    rw [hxx, ← pu p]
    exact evolution_eq one_ne_zero hu hg hh (τ p)
  · intro x
    exact (evolution_trace 1 hu hg hh (x+d)).trans (pg x)
  · intro x
    exact (evolution_velocity one_ne_zero hu hg hh (x+d)).trans (ph x)

#print axioms term_local
#print axioms evolution_local
#print axioms evolution_period
end ADM.Gowdy.Cauchy
