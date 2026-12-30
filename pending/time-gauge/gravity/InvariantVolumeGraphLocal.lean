import InvariantVolumeGraphCrossing
import InvariantVolumeGraphLine

/-! # Every sampled local label is essentially uniformly bounded

The quantifier over spatial points is inside a single almost-everywhere
statement. The bound may depend on the label, including its differentiation
order. The sampling need not have any topology on configuration space.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation.Sampling
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)

theorem strip_bound (a : L) (θ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ, ∀ᵐ w ∂μ, ∀ x : Point, |x 0-θ| ≤ r →
      |eval x (region.read (s.q w) a)| ≤ c := by
  obtain ⟨r₀,h₀,e₀⟩ := s.local_weighted a θ
  obtain ⟨r₁,h₁,e₁⟩ := s.local_weighted (region.space.d 0 a) θ
  obtain ⟨r₂,h₂,e₂⟩ := s.local_weighted (region.space.d 0 (region.space.d 0 a)) θ
  let r := min (min r₀ r₁) (min r₂ (min 1 (Real.pi/2)))
  have hr : 0 < r := by unfold r; positivity
  have hr₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hu : r ≤ min 1 (Real.pi/2) := (min_le_right _ _).trans (min_le_right _ _)
  have hπ := (hu.trans (min_le_right _ _)).trans_lt (half_lt_self Real.pi_pos)
  refine ⟨r,hr,2*(4*r + (Real.sin r)⁻¹ + 2),?_⟩
  filter_upwards [e₀,e₁,e₂] with w h g k
  intro x hx
  let t := x 0 - θ
  let y := x - t • axis 0
  have hy : y 0 = θ := by simp [y,t,axis]
  let v := region.read (s.q w) a
  simp only [Region.read_space] at g k
  have he := Thin.sine_removal (hasDerivAt_axis 0 v y)
    (hasDerivAt_axis 0 (chart.d 0 v) y) hr (hu.trans (min_le_left _ _)) hπ
    (fun u hu => h y hy u (hu.trans hr₀)) (fun u hu => g y hy u (hu.trans hr₁))
    (fun u hu => k y hy u (hu.trans hr₂)) t hx
  simpa only [y,sub_add_cancel] using he

theorem local_bound (a : L) : ∃ c : ℝ, ∀ᵐ w ∂μ, ∀ x : Point,
    |eval x (region.read (s.q w) a)| ≤ c := by
  classical
  choose r hr c hc using s.strip_bound a
  let U := fun θ : ℝ => {t : ℝ | |t-θ| < r θ}
  have ho (θ : ℝ) : IsOpen (U θ) :=
    isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
  have he : Set.Icc (0:ℝ) (2*Real.pi) ⊆ ⋃ θ, U θ := by
    intro t _
    exact Set.mem_iUnion.mpr ⟨t,by simpa only [U,Set.mem_setOf_eq,sub_self,abs_zero] using hr t⟩
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover U ho he
  refine ⟨∑ θ ∈ F, |c θ|,?_⟩
  have hh : ∀ᵐ w ∂μ, ∀ θ : ↥F, ∀ x : Point, |x 0-θ.val| ≤ r θ.val →
      |eval x (region.read (s.q w) a)| ≤ c θ.val := ae_all_iff.mpr fun θ => hc θ.val
  filter_upwards [hh] with w hw
  intro x
  obtain ⟨n,hn⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 0) 0).exists
  rw [zero_add] at hn
  let y := x - n • ((2*Real.pi) • axis 0)
  have hy : y 0 ∈ Set.Icc (0:ℝ) (2*Real.pi) := by
    simpa only [y,Pi.sub_apply,Pi.smul_apply,axis,if_true,smul_eq_mul,mul_one] using
      Set.Ico_subset_Icc_self hn
  obtain ⟨θ,hθ,hu⟩ := Set.mem_iUnion₂.mp (hF hy)
  have hb := hw ⟨θ,hθ⟩ y (le_of_lt hu)
  have hx : eval y (region.read (s.q w) a) = eval x (region.read (s.q w) a) :=
    (periodic _ 0).sub_zsmul_eq n
  rw [hx] at hb
  exact hb.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun t => |c t|) (fun _ _ => abs_nonneg _) hθ))

#print axioms strip_bound
#print axioms local_bound
end ADM.Quantum.HJ.Oscillation.Sampling
