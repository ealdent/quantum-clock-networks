import GowdyVolumeUVSlabBase
import GowdyVolumeUVSectionDeriv

/-! # Interior differentiation with a common time interval

For a given interior time, extend the section outside the interval
by its value at that time. This preserves the germ and makes the
anchored secant estimate global.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVSlab
open MeasureTheory Filter History Set TopologicalSpace
open ArealWindow (event event_ae event_le)
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 3100
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E]
variable {F : ℝ → ℝ → E} {L U : ℝ}

variable [InnerProductSpace ℂ E]
variable {x : ℝ → Kin E} {f : Weyl.H} {a C : ℝ}

theorem deriv_exists (ha : a ∈ Ioo L U)
    (hx : ∀ b ∈ Icc L U, ∀ᵐ k : ℝ, x b k = f k • F b k)
    (hd : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a)
    (hb : ∀ b ∈ Icc L U, ∀ c ∈ Icc L U, ∀ᵐ k : ℝ, f k ≠ 0 →
      ‖F b k - F c k‖ ≤ C * |b-c|) :
    ∃ y : Kin E, (∀ᵐ k : ℝ, y k = f k • deriv (fun b => F b k) a) ∧ HasDerivAt x y a := by
  let τ (b : ℝ) := if b ∈ Icc L U then b else a
  have ha' : a ∈ Icc L U := Ioo_subset_Icc_self ha
  have ht (b : ℝ) : τ b ∈ Icc L U := by
    by_cases h : b ∈ Icc L U
    · rwa [show τ b = b from if_pos h]
    rwa [show τ b = a from if_neg h]
  have he : τ =ᶠ[𝓝 a] id := by
    filter_upwards [Icc_mem_nhds ha.1 ha.2] with b h using if_pos h
  have he' (k : ℝ) : (fun b => F (τ b) k) =ᶠ[𝓝 a] (fun b => F b k) :=
    he.fun_comp (fun b => F b k)
  have hd' : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F (τ b) k) a :=
    hd.mono fun k hk => hk.congr_of_eventuallyEq (he' k)
  have hb' (b : ℝ) (_ : |b-a| ≤ 1) :
      ∀ᵐ k : ℝ, f k ≠ 0 → ‖F (τ b) k - F (τ a) k‖ ≤ |C| * |b-a| := by
    rw [show τ a = a from if_pos ha']
    by_cases h : b ∈ Icc L U
    · rw [show τ b = b from if_pos h]
      filter_upwards [hb b h a ha'] with k hk hn
      exact (hk hn).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
    rw [show τ b = a from if_neg h]
    exact ae_of_all _ fun _ _ => by rw [sub_self,norm_zero]; positivity
  obtain ⟨y,hy,hder⟩ := VolumeUVSectionDeriv.deriv_exists (x := fun b => x (τ b))
    (F := fun b => F (τ b)) (fun b => hx _ (ht b)) hd' hb'
  refine ⟨y,?_,hder.congr_of_eventuallyEq (he.fun_comp x).symm⟩
  filter_upwards [hy] with k hk
  rwa [← (he' k).deriv_eq]

theorem differentiate (ha : a ∈ Ioo L U)
    (hx : ∀ b : ℝ, ∀ᵐ k : ℝ, x b k = f k • F b k)
    (hd : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a)
    (hb : ∀ b ∈ Icc L U, ∀ c ∈ Icc L U, ∀ᵐ k : ℝ, f k ≠ 0 →
      ‖F b k - F c k‖ ≤ C * |b-c|) :
    DifferentiableAt ℝ x a := by
  obtain ⟨_,_,hy⟩ := deriv_exists ha (fun b _ => hx b) hd hb
  exact hy.differentiableAt

theorem identify (ha : a ∈ Ioo L U)
    (hx : ∀ b : ℝ, ∀ᵐ k : ℝ, x b k = f k • F b k)
    (hd : ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a)
    (hb : ∀ b ∈ Icc L U, ∀ c ∈ Icc L U, ∀ᵐ k : ℝ, f k ≠ 0 →
      ‖F b k - F c k‖ ≤ C * |b-c|) :
    ∀ᵐ k : ℝ, deriv x a k = f k • deriv (fun b => F b k) a := by
  obtain ⟨_,hy,hd'⟩ := deriv_exists ha (fun b _ => hx b) hd hb
  rwa [hd'.deriv]

/-- The same scalar packets work for every interior time. Only values on
the closed interval are required of any representing section. -/
theorem packets_differentiable (hm : ∀ b, StronglyMeasurable (F b))
    (hc : ∀ k, Continuous (fun b => F b k))
    (hd : ∀ᵐ k : ℝ, ∃ C : ℝ, ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      ‖F b k - F c k‖ ≤ C * |b-c|)
    (hf : ∀ a ∈ Ioo L U, ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a) (f : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 f) ∧
      (∀ N : ℕ, ∀ᵐ k : ℝ, f k = 0 → g N k = 0) ∧
      ∀ (N : ℕ) (x : ℝ → Kin E), (∀ b ∈ Icc L U, ∀ᵐ k : ℝ, x b k = g N k • F b k) →
        ∀ a ∈ Ioo L U, DifferentiableAt ℝ x a ∧
          ∀ᵐ k : ℝ, deriv x a k = g N k • deriv (fun b => F b k) a := by
  obtain ⟨g,hg,hbound,hs⟩ := packets_support hm hc hd f
  refine ⟨g,hg,hs,?_⟩
  intro N x hx a ha
  obtain ⟨_,hy,hd'⟩ := deriv_exists ha hx (hf a ha) (hbound N)
  exact ⟨hd'.differentiableAt,by rwa [hd'.deriv]⟩

#print axioms deriv_exists
#print axioms differentiate
#print axioms identify
#print axioms packets_differentiable

end ADM.Gowdy.VolumeUVSlab
