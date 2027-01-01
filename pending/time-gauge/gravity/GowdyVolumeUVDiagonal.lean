import GowdyVolumeUVDiagonalBase

/-! # One approximating family for all real times

The windows for the intervals [-j,j] are imposed simultaneously.
The derivative for a fixed time is identified almost everywhere in
momentum. Its exceptional set is allowed to depend on that time.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVSlab
open MeasureTheory Filter History Set TopologicalSpace
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 3100
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : ℝ → ℝ → E}

theorem all_packets_support (hm : ∀ b, StronglyMeasurable (F b))
    (hc : ∀ k, Continuous (fun b => F b k))
    (hd : ∀ L U : ℝ, ∀ᵐ k : ℝ, ∃ C : ℝ, ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      ‖F b k - F c k‖ ≤ C * |b-c|)
    (hf : ∀ a : ℝ, ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a)
    (f : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 f) ∧
      (∀ N, ∀ᵐ k : ℝ, f k = 0 → g N k = 0) ∧
      ∀ (N : ℕ) (x : ℝ → Kin E), (∀ b, ∀ᵐ k : ℝ, x b k = g N k • F b k) →
        ∀ a : ℝ, DifferentiableAt ℝ x a ∧
          ∀ᵐ k : ℝ, deriv x a k = g N k • deriv (fun b => F b k) a := by
  obtain ⟨g,hg,hs⟩ := simultaneous
    (S := fun j => window F (-(j:ℝ)) j)
    (fun j => window_measurable hm hc _ _)
    (fun j => window_eventually (hd _ _)) f
  refine ⟨g,hg,?_,?_⟩
  · intro N
    obtain ⟨_,hN⟩ := hs N
    filter_upwards [hN] with k hk hz
    exact Classical.byContradiction fun hn => (hk hn).1 hz
  intro N x hx a
  obtain ⟨m,hN⟩ := hs N
  obtain ⟨j,hj⟩ := exists_nat_gt |a|
  have ha : a ∈ Ioo (-(j:ℝ)) j := abs_lt.mp hj
  have hb : ∀ b ∈ Icc (-(j:ℝ)) j, ∀ c ∈ Icc (-(j:ℝ)) j, ∀ᵐ k : ℝ,
      g N k ≠ 0 → ‖F b k - F c k‖ ≤ (m j:ℝ) * |b-c| := by
    intro b hb c hc
    filter_upwards [hN] with k hk hn using (hk hn).2 j b hb c hc
  obtain ⟨_,hy,hd'⟩ := deriv_exists ha (fun b _ => hx b) (hf a) hb
  exact ⟨hd'.differentiableAt,by rwa [hd'.deriv]⟩

theorem all_packets (hm : ∀ b, StronglyMeasurable (F b))
    (hc : ∀ k, Continuous (fun b => F b k))
    (hd : ∀ L U : ℝ, ∀ᵐ k : ℝ, ∃ C : ℝ, ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      ‖F b k - F c k‖ ≤ C * |b-c|)
    (hf : ∀ a : ℝ, ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => F b k) a)
    (f : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 f) ∧
      ∀ (N : ℕ) (x : ℝ → Kin E), (∀ b, ∀ᵐ k : ℝ, x b k = g N k • F b k) →
        Differentiable ℝ x := by
  obtain ⟨g,hg,_,he⟩ := all_packets_support hm hc hd hf f
  exact ⟨g,hg,fun N x hx a => (he N x hx a).1⟩

#print axioms all_packets_support
#print axioms all_packets

end ADM.Gowdy.VolumeUVSlab
