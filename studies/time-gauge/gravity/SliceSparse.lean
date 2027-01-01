import SliceFrame
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds

/-! # A cubic contact estimate with arbitrary finite costs at individual times -/
noncomputable section
namespace ADM.Slice.Sparse
open Filter Set
open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {Y v : ℝ → A} {K : ℝ → ℝ} {U : Set ℝ} {t C M : ℝ}

/-- It suffices to approach the observation time along one net with bounded costs.
The real constant C and the real function K need not be nonnegative. -/
theorem commute_of_net {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] t)
    {a B : A} (hx : Commute B (Y t)) (hy : HasDerivAt Y a t)
    (he : ∀ᶠ s in l, ‖B * Y s - Y s * B‖^2 ≤ C * |s-t|^3 * K s)
    (hb : ∀ᶠ s in l, |K s| ≤ M) : Commute B a := by
  have hd := (hy.const_mul B).fun_sub (hy.mul_const B)
  have hv := ((hasDerivAt_iff_tendsto_slope.mp hd).norm.pow 2).mono_left hl
  have ht : Tendsto (fun s : ℝ => s) l (𝓝 t) := hl.trans nhdsWithin_le_nhds
  have hu : Tendsto (fun s : ℝ => |C| * |s-t| * M) l (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero,zero_mul] using
      (((ht.sub_const t).abs.const_mul |C|).mul_const M)
  have hz : ‖B * a - a * B‖^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto hv hu
    filter_upwards [eventually_mem_nhdsWithin.filter_mono hl,he,hb] with s hs hc hk
    have hst : s ≠ t := hs
    rw [slope_def_module,hx.eq,sub_self,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,
      mul_pow,inv_pow,inv_mul_le_iff₀ (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hst)) 2)]
    calc
      _ ≤ |C * |s-t|^3 * K s| := hc.trans (le_abs_self _)
      _ = |C| * |s-t|^3 * |K s| := by rw [abs_mul,abs_mul,abs_pow,abs_abs]
      _ ≤ |C| * |s-t|^3 * M := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))))

/-- A failure is isolated in every bounded-cost sublevel of the given time set. -/
theorem isolated {a B : A} (hx : Commute B (Y t)) (hy : HasDerivAt Y a t)
    (he : ∀ᶠ s in 𝓝[U] t, ‖B * Y s - Y s * B‖^2 ≤ C * |s-t|^3 * K s)
    (hn : ¬ Commute B a) (M : ℝ) :
    𝓝[{s ∈ U | |K s| ≤ M} ∩ {t}ᶜ] t = ⊥ := by
  by_contra h
  let l := 𝓝[{s ∈ U | |K s| ≤ M} ∩ {t}ᶜ] t
  haveI : l.NeBot := ⟨h⟩
  have h₁ : l ≤ 𝓝[≠] t := nhdsWithin_mono _ inter_subset_right
  have h₂ : l ≤ 𝓝[U] t := nhdsWithin_mono _ (fun _ h => h.1.1)
  apply hn
  apply commute_of_net (M := M) h₁ hx hy (he.filter_mono h₂)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hs.1.2

/-- The hypotheses need hold only at the candidate failure times. No regularity
or boundedness of K, or even measurability of U, is required. -/
theorem countable_cross_at (U : Set ℝ) (Y v : ℝ → A) (K : ℝ → ℝ) :
    {t ∈ U | HasDerivAt Y (v t) t ∧ ∃ X : A, Commute X (Y t) ∧
      (∃ C : ℝ, ∀ᶠ s in 𝓝[U] t, ‖X * Y s - Y s * X‖^2 ≤ C * |s-t|^3 * K s) ∧
      ¬ Commute X (v t)}.Countable := by
  let S (n : ℕ) := {s ∈ U | |K s| ≤ (n : ℝ)}
  have hc : ∀ n : ℕ, {t ∈ S n | 𝓝[S n ∩ Ioi t] t = ⊥}.Countable :=
    fun _ => countable_setOf_isolated_right_within
  refine (countable_iUnion hc).mono ?_
  rintro t ⟨ht,hy,X,hx,⟨C,he⟩,hn⟩
  obtain ⟨n,hN⟩ := exists_nat_gt |K t|
  refine mem_iUnion.mpr ⟨n,⟨ht,hN.le⟩,?_⟩
  apply bot_unique
  rw [← isolated hx hy he hn (n : ℝ)]
  exact nhdsWithin_mono _ fun s hs => ⟨hs.1, (show t < s from hs.2).ne'⟩

/-- A single countable exceptional set works simultaneously for every choice of
test X, even if the choice varies from one time to the next. -/
theorem countable_cross (K : ℝ → ℝ) (hy : ∀ t ∈ U, HasDerivAt Y (v t) t) :
    {t ∈ U | ∃ X : A, Commute X (Y t) ∧
      (∃ C : ℝ, ∀ᶠ s in 𝓝[U] t, ‖X * Y s - Y s * X‖^2 ≤ C * |s-t|^3 * K s) ∧
      ¬ Commute X (v t)}.Countable := by
  refine (countable_cross_at U Y v K).mono ?_
  rintro t ⟨ht, h⟩
  exact ⟨ht,hy t ht,h⟩

theorem countable_at (U : Set ℝ) (Y v : ℝ → A) (K : ℝ → ℝ) :
    {t ∈ U | HasDerivAt Y (v t) t ∧
      (∃ C : ℝ, ∀ᶠ s in 𝓝[U] t, ‖Y t * Y s - Y s * Y t‖^2 ≤ C * |s-t|^3 * K s) ∧
      ¬ Commute (Y t) (v t)}.Countable := by
  refine (countable_cross_at U Y v K).mono ?_
  rintro t ⟨ht,hy,he,hn⟩
  exact ⟨ht,hy,Y t,Commute.refl _,he,hn⟩

theorem countable_v (hy : ∀ t ∈ U, HasDerivAt Y (v t) t)
    (he : ∀ t ∈ U, ∃ C : ℝ, ∀ᶠ s in 𝓝[U] t,
      ‖Y t * Y s - Y s * Y t‖^2 ≤ C * |s-t|^3 * K s) :
    {t ∈ U | ¬ Commute (Y t) (v t)}.Countable := by
  refine (countable_at U Y v K).mono ?_
  rintro t ⟨ht, hn⟩
  exact ⟨ht, hy t ht, he t ht, hn⟩

/-- The scale K is an arbitrary real-valued function shared across times.
The prefactor C and the neighborhood can depend on each observation time. -/
theorem countable (hy : ∀ t ∈ U, DifferentiableAt ℝ Y t)
    (he : ∀ t ∈ U, ∃ C : ℝ, ∀ᶠ s in 𝓝[U] t,
      ‖Y t * Y s - Y s * Y t‖^2 ≤ C * |s-t|^3 * K s) :
    {t ∈ U | ¬ Commute (Y t) (deriv Y t)}.Countable :=
  countable_v (fun t ht => (hy t ht).hasDerivAt) he

#print axioms countable_cross_at
#print axioms countable_cross
#print axioms countable_at
#print axioms countable_v
#print axioms countable
#print axioms commute_of_net
#print axioms isolated
end ADM.Slice.Sparse
