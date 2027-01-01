import EinsteinLoopBand

/-! # The TT cone supplies a fixed positive mass in every high band -/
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
open EinsteinVertex.Collinear (orient_support)

variable {F : Triad → ℝ}

theorem Critical.band_lower (h : Critical F) (e : Catalog) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ N : ℕ in atTop, L ≤ ∑ g ∈ band e N, F g.val := by
  obtain ⟨C,hC,_,grid⟩ := Shell.rich
  obtain ⟨A,R,hA,hn,hb⟩ := h.lower
  refine ⟨C * (A / 14^6),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with N hN hR
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨S,hi,hc,hg⟩ := grid N hN
  have hinj : Set.InjOn (Burst.orient e) ↑S := by
    intro g hgs k hks he
    apply hi hgs hks
    change g.support = k.support
    rw [← orient_support e g,← orient_support e k,he]
  have hsub : S.image (Burst.orient e) ⊆ band e N := by
    intro g hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact good_mem e hN (hg a ha)
  have hmass (g : Triad) (ha : g ∈ S) :
      A / 14^6 ≤ (N:ℝ)^6 * F (Burst.orient e g).val := by
    obtain ⟨lo,high,_,_,_,hv⟩ := (hg g ha).ratio hp
    have hS := (frequencies g).positive
    have hh := hb (Burst.orient e g).val
      (by rw [Shell.orient_sum]; exact hR.trans lo)
      (by rwa [Shell.orient_sum,orient_V])
    rw [Shell.orient_sum] at hh
    have he := div_le_div_of_nonneg_left hA.le (pow_pos hS 6)
      (pow_le_pow_left₀ hS.le high 6)
    calc
      _ = (N:ℝ)^6 * (A / (14*N)^6) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (he.trans hh) (by positivity)
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (f := fun g : Ordered e => F g.val)
    hsub (fun _ hg _ => hn _ (hR.trans (band_sum_ge hg).le))
  rw [Finset.sum_image hinj] at hu
  apply (mul_le_mul_iff_right₀ (pow_pos hp 6)).mp
  calc
    _ = C*(N:ℝ)^6*(A/14^6) := by ring
    _ ≤ S.card * (A/14^6) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ∑ _ ∈ S, A/14^6 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ g ∈ S, (N:ℝ)^6 * F (Burst.orient e g).val := Finset.sum_le_sum hmass
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem Critical.increment (h : Critical F) (e : Catalog) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ N : ℕ in atTop,
      A ≤ radial e F (8*N) - radial e F N ∧ radial e F (8*N) - radial e F N ≤ B := by
  obtain ⟨A,hA,hl⟩ := h.band_lower e
  obtain ⟨B,hB,hu⟩ := h.band_upper e
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [hl,eventually_gt_atTop (0:ℕ)] with N hn hp
  rw [radial_step]
  exact ⟨hn,(Finset.sum_le_sum (fun _ _ => le_abs_self _)).trans (hu N hp)⟩

theorem Critical.radial_mono (h : Critical F) (e : Catalog) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → radial e F N ≤ radial e F M := by
  obtain ⟨_,R,_,hn,_⟩ := h.lower
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with N hN M hm
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (EinsteinVertex.Collinear.cutoff_mono e (sites_mono hm))
  intro g _ hgn
  apply hn _
  by_contra! hs
  apply hgn
  apply cutoff_iff.mpr
  have h' := hs.trans_le hN
  change siteK g.val.a + siteK g.val.b + siteK g.val.d < N at h'
  have ha := siteK_pos g.val.a
  have hb := siteK_pos g.val.b
  have hd := siteK_pos g.val.d
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms Critical.band_lower
#print axioms Critical.increment
#print axioms Critical.radial_mono
end ADM.Quantum.HJ.TensorCubic.Loop
