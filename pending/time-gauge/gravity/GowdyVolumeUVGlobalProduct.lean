import GowdyVolumeUVPhasePass

/-! # Strong derivative at a moving product vector -/
noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {h : Vacuum H} {V : ℝ → ℕ → Op H} {a : ℝ}

theorem unitary_deriv {X : ℝ → H} {d : H} (A : Op H) (hd : HasDerivAt X d a) :
    HasDerivAt (fun t => A (X t)) (A d) a :=
  (A.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a hd

/-- Compare two times in a common frame. The reference vector for the
relative motion is the original product vacuum. -/
theorem moving_word {f : Word h} {w : ℕ → ℝ} {d : ℕ → H}
    (hv : ∀ b, Admissible h (V b))
    (hc : ∀ n x, Continuous (fun b => V b n x))
    (hd : ∀ n, HasDerivAt (fun b => V b n (f.val n)) (d n) a)
    (hw : Summable w) (hw0 : ∀ n, 0 ≤ w n)
    (hb : ∀ᶠ b in 𝓝 a, ∀ n : ℕ, let z := ⟪V a n h.val,V b n h.val⟫_ℂ
      ‖z-1‖ ≤ w n * |b-a| ∧ 1-z.re ≤ w n * |b-a|^2) :
    ∃ y : Space h,
      Tendsto (fun N => ∑ n ∈ Finset.range N,
        implement h (V a) (hv a) (slot f n ((V a n).symm (d n)))) atTop (𝓝 y) ∧
      HasDerivAt (fun b => implement h (V b) (hv b) (ket f)) y a := by
  let U (b : ℝ) (n : ℕ) := (V b n).trans (V a n).symm
  let P (b : ℝ) := implement h (V b) (hv b)
  let Y (b : ℝ) := (P a).symm (P b (ket f))
  have ht (b : ℝ) : Tendsto (fun N => cutoff h (U b) N (ket f)) atTop (𝓝 (Y b)) := by
    have hu : Admissible h (U b) := (hv b).trans (hv a).inverse
    have eq : Y b = implement h (U b) hu (ket f) := by
      unfold Y P
      rw [implement_symm,implement_comp _ _ _ (U b) _ _ hu (fun _ _ => rfl)]
    rw [eq]
    exact implement_tendsto _ _ hu _
  have hi (n : ℕ) (x : H) : U a n x = x := (V a n).symm_apply_apply x
  have hj (n : ℕ) (x : H) : Continuous (fun b => U b n x) :=
    (V a n).symm.continuous.comp (hc n x)
  have he (b : ℝ) (n : ℕ) : ⟪h.val,U b n h.val⟫_ℂ = ⟪V a n h.val,V b n h.val⟫_ℂ := by
    rw [← (V a n).inner_map_map h.val (U b n h.val)]
    simp only [U, LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨y,hy,hy'⟩ := product_derivative_phase (f := f)
    (d := fun n => (V a n).symm (d n)) hi hj
    (fun n => unitary_deriv (V a n).symm (hd n)) ht hw hw0 (by simpa only [he] using hb)
  refine ⟨P a y,?_,?_⟩
  · refine (((P a).continuous.tendsto _).comp hy).congr fun N => ?_
    simp only [Function.comp_apply,map_sum,P]
  · have hx := unitary_deriv (P a) hy'
    simp only [Y,LinearIsometryEquiv.apply_symm_apply] at hx
    exact hx

#print axioms unitary_deriv
#print axioms moving_word

end ADM.Gowdy.VolumeUVProduct
