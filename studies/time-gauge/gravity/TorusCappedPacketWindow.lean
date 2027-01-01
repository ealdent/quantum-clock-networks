import TorusCappedPacketTilt
import TorusAntiWickProjection

/-! # Positive occupations on a fixed finite set of modes -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Capped
open Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {α : Labels} {R : Finset AllMode} {C h : ℝ}

/-- Every positive occupation on R with at most N particles. -/
def window (R : Finset AllMode) (N : ℕ) : Finset AllOcc :=
  ((Bargmann.cutoff ↥R N).image (Multiset.map (fun i : ↥R => i.val))).erase 0

theorem mem_window {μ : AllOcc} {N : ℕ} :
    μ ∈ window R N ↔ 0 < μ.card ∧ (∀ i ∈ μ, i ∈ R) ∧ μ.card ≤ N := by
  rw [window, Finset.mem_erase, Finset.mem_image, Multiset.card_pos]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ν, hν, rfl⟩
    rw [Multiset.card_map]
    refine ⟨?_, (Bargmann.mem_cutoff ν N).mp hν⟩
    intro i hi
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hi
    exact j.property
  · rintro ⟨hs, hn⟩
    let e : ↥R ↪ AllMode := Function.Embedding.subtype (· ∈ R)
    obtain ⟨ν, rfl⟩ := supported μ e fun i hi => ⟨⟨i, hs i hi⟩, rfl⟩
    rw [Multiset.card_map] at hn
    exact ⟨ν, (Bargmann.mem_cutoff ν N).mpr hn, rfl⟩

theorem original_support (ha : SquareSummable α) (hs : ∀ i, i ∉ R → α i = 0)
    {μ : AllOcc} (hx : Fixed.original α ha h μ ≠ 0) : ∀ i ∈ μ, i ∈ R := by
  intro i hi
  by_contra hn
  have hz : Fixed.label α h i = 0 := by simp [Fixed.label, hs i hn]
  have he : Bargmann.mono μ (Fixed.label α h) = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨i, hi, hz⟩)
  exact hx (by rw [Fixed.original, Fixed.vector_coeff, coeff, he, zero_div, mul_zero])

/-- The neutral projection kills charged coordinates and leaves the rest
unchanged before normalization. -/
theorem packet_le (ha : SquareSummable α) (h : ℝ) (μ : AllOcc) :
    ‖(Fixed.packet α ha h).val μ‖ ^ 2 ≤
      (Fixed.success α ha h)⁻¹ * ‖Fixed.original α ha h μ‖ ^ 2 := by
  by_cases hn : momentum μ = 0
  · let x := Fixed.original α ha h
    have he : (Ray.onto x).val μ = x μ := by
      rw [← basis_left]
      change ⟪ket μ hn, Ray.onto x⟫_ℂ = x μ
      rw [Ray.onto, Submodule.inner_orthogonalProjection_eq_of_mem_left]
      exact basis_left _ _
    change ‖(‖Ray.onto x‖ : ℂ)⁻¹ • (Ray.onto x).val μ‖ ^ 2 ≤ (‖Ray.onto x‖ ^ 2)⁻¹ * ‖x μ‖ ^ 2
    rw [he, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
  · rw [(mem_neutral _).mp (Fixed.packet α ha h).property μ hn, norm_zero, zero_pow (by decide)]
    exact mul_nonneg (inv_pos.mpr (Fixed.success_pos ha h)).le (sq_nonneg _)

def cut (E : Finset AllOcc) (x : ↥neutral) : ↥neutral :=
  ⟨project E x.val, by
    intro μ hμ
    rw [project_coeff, (mem_neutral _).mp x.property μ hμ, ite_self]⟩

def raw (R : Finset AllMode) (C : ℝ) (α : Labels) (ha : SquareSummable α) (h : ℝ) : ↥neutral :=
  cut (window R ⌊C / h⌋₊) (Fixed.packet α ha h)

theorem raw_entry (ha : SquareSummable α) (μ : AllOcc) :
    (raw R C α ha h).val μ =
      if μ ∈ window R ⌊C / h⌋₊ then (Fixed.packet α ha h).val μ else 0 :=
  project_coeff _ _ _

#print axioms mem_window
#print axioms packet_le
#print axioms raw_entry
end ADM.Quantum.AntiWick.Infinite.Packet.Capped
