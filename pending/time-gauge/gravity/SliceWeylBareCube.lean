import SliceWeylBareMass

/-! # A full three-dimensional block of pairs within the controlled frequency range -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bare
open Set Filter ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.LatticeCharge (Site)
open ADM.Quantum.Osgood (siteFreq siteFreq_pos clockU atPlanck)
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.Osgood.Pair.Sample (Hilbert)
open ADM.Quantum.Osgood.Pair.Escape (few bounded project project_le project_apply
  project_inner project_idem project_mono mass_sum source source_mass sparse_test)
open ADM.Quantum.AntiWick.Infinite (AllMode AllOcc)
open ADM.Quantum.AntiWick.Infinite.Occupation (ParticleCap ModeBound TotalBound)
open scoped Topology InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
variable {x y : Hilbert} {s c a h t δ ε B M b r : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {n N L R : ℕ} {i : Site} {S : Finset Site}

open ADM.Quantum.Osgood.Pair.Escape (floor_pos wave_floor)

/-- Use the Wedge parametrization with the longer longitudinal interval.
The oscillating phase estimates for the narrower wedge are unnecessary here. -/
def cube (n : ℕ) : Finset Site :=
  (Wedge.rows n ×ˢ Finset.range (n^5)).image (fun p => Wedge.point n p.1 p.2)

theorem cube_card (n : ℕ) : (cube n).card = n^15 := by
  rw [cube,Finset.card_image_of_injective _ (Wedge.injective n),
    Finset.card_product,Wedge.card_rows,Finset.card_range,← pow_add]

theorem cube_freq (hi : i ∈ cube n) :
    (n:ℝ)^5 ≤ siteFreq i ∧ siteFreq i ≤ 4*(n:ℝ)^5 := by
  obtain ⟨⟨v,j⟩,hv,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hr,hj⟩ := Finset.mem_product.mp hv
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Wedge.pos_of_row hr
  have hx : (j:ℝ)+1 ≤ (n:ℝ)^5 := by exact_mod_cast Finset.mem_range.mp hj
  have hy : (v.1:ℝ) ≤ (n:ℝ)^5 := by exact_mod_cast (Wedge.row_valid hr).1.le
  have hz : (v.2:ℝ) ≤ (n:ℝ)^5 := by exact_mod_cast (Wedge.row_valid hr).2.le
  rw [Wedge.freq_eq]
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    exact ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg v.1)) 2).trans
      (le_add_of_nonneg_left (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hx' : (n:ℝ)^4 + 1 + j ≤ 2*(n:ℝ)^5 :=
    by linarith only [hx,pow_le_pow_right₀ hn (show 4 ≤ 5 by decide)]
  have hy' : (n:ℝ)^5 + v.1 ≤ 2*(n:ℝ)^5 := by linarith only [hy]
  have hz' : (n:ℝ)^5 + v.2 ≤ 2*(n:ℝ)^5 := by linarith only [hz]
  nlinarith only [pow_le_pow_left₀ (by positivity) hx' 2,pow_le_pow_left₀ (by positivity) hy' 2,
    pow_le_pow_left₀ (by positivity) hz' 2,sq_nonneg ((n:ℝ)^5)]

theorem cube_squeeze (s : ℝ) (hc : c ≠ 0) (a : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ cube n, ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      Escape.floor a δ ≤ ‖v (gain s c i) t‖ := by
  have hp : 0 < |scale s c| := abs_pos.mpr
    (mul_ne_zero (div_ne_zero (by norm_num) hc) (Real.exp_pos _).ne')
  have hn : Tendsto (fun n : ℕ => (n:ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop (2 / Escape.floor a δ / |scale s c|))]
    with n h i hi t hδ ht
  apply wave_floor hd _ hδ ht
  rw [gain,abs_mul,abs_of_pos (siteFreq_pos _)]
  exact (div_le_iff₀' hp).mp (h.trans (cube_freq hi).1)

#print axioms cube_card
#print axioms cube_freq
#print axioms cube_squeeze
end ADM.Slice.Tidal.Fock.Bare
