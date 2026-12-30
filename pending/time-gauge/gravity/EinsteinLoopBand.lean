import EinsteinLoopTriangle

/-! # Upper estimate per fixed-ratio frequency band -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


open scoped Classical
open EinsteinVertex.Collinear (cutoff_mono orient_support)
variable (e : Catalog)

def band (N : ℕ) := cutoff e (sites (8*N)) \ cutoff e (sites N)

def radial (F : Triad → ℝ) (N : ℕ) := ∑ g ∈ cutoff e (sites N), F g.val

theorem radial_step (F : Triad → ℝ) (N : ℕ) :
    radial e F (8*N) - radial e F N = ∑ g ∈ band e N, F g.val := by
  exact sub_eq_iff_eq_add.mpr (Finset.sum_sdiff (cutoff_mono e
    (sites_mono (show N ≤ 8*N by omega)))).symm

theorem cutoff_iff {e : Catalog} {g : Ordered e} {N : ℕ} :
    g ∈ cutoff e (sites N) ↔
      siteK g.val.a ≤ N ∧ siteK g.val.b ≤ N ∧ siteK g.val.d ≤ N := by
  simp [mem_cutoff,Triad.support,Finset.insert_subset_iff,mem_sites]

theorem band_sum_ge {e : Catalog} {N : ℕ} {g : Ordered e} (hg : g ∈ band e N) :
    (N:ℝ) < (frequencies g.val).sum := by
  by_contra! h
  apply (Finset.mem_sdiff.mp hg).2
  apply cutoff_iff.mpr
  change siteK g.val.a + siteK g.val.b + siteK g.val.d ≤ N at h
  have ha := siteK_pos g.val.a
  have hb := siteK_pos g.val.b
  have hd := siteK_pos g.val.d
  exact ⟨by linarith,by linarith,by linarith⟩

theorem good_mem {N : ℕ} (hN : 0 < N) {g : Triad} (hg : Shell.Good N g) :
    Burst.orient e g ∈ band e N := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  simp only [band,Finset.mem_sdiff,mem_cutoff,orient_support]
  have hx := hg.x
  have hy := hg.y
  have hz := hg.z
  simp only [Set.mem_Ioo] at hx hy hz
  constructor
  · simp only [Triad.support,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_sites,
      Nat.cast_mul,Nat.cast_ofNat]
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro he
    have h := mem_sites.mp (he (show g.a ∈ g.support by simp [Triad.support]))
    linarith

theorem Critical.band_upper {F : Triad → ℝ} (h : Critical F) (e : Catalog) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 0 < N → (∑ g ∈ band e N, |F g.val|) ≤ B := by
  obtain ⟨C,hC,he⟩ := h.upper
  refine ⟨C * 2 * 12000000 * 8^3,by positivity,fun N hN => ?_⟩
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have estimate (g : Ordered e) (hg : g ∈ band e N) :
      |F g.val| * (N:ℝ)^3 ≤ C * 2 * triWeight g.val := by
    let T := frequencies g.val
    have hs := T.positive
    have hp := prod_pos T
    calc
      _ ≤ |F g.val| * T.sum^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le (band_sum_ge hg).le _) (abs_nonneg _)
      _ = |F g.val| * T.sum^2 * T.prod * T.sum / T.prod := by field_simp
      _ ≤ C * e₁ T * T.sum / T.prod := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (he g.val) hs.le) hp.le
      _ = C * (e₁ T * T.sum / T.prod) := by ring
      _ ≤ C * (2 * triWeight g.val) :=
        mul_le_mul_of_nonneg_left (triWeight_le _) hC.le
      _ = _ := by ring
  apply (mul_le_mul_iff_left₀ (pow_pos hn 3)).mp
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ g ∈ band e N, C * 2 * triWeight g.val := Finset.sum_le_sum estimate
    _ ≤ ∑ g ∈ cutoff e (sites (8*N)), C * 2 * triWeight g.val :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => mul_nonneg (by positivity) (triWeight_nonneg _))
    _ ≤ C * 2 * (12000000 * ((↑(8*N):ℝ)^3)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (triWeight_sum e _) (by positivity)
    _ = _ := by push_cast; ring

#print axioms band_sum_ge
#print axioms good_mem
#print axioms Critical.band_upper
end ADM.Quantum.HJ.TensorCubic.Loop
