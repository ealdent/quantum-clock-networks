import EinsteinLoopCritical

/-! # Exact radial cutoffs and a cubic lattice counting estimate -/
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


theorem finite_sites (N : ℕ) : Set.Finite {a : Site | siteK a ≤ N} := by
  have ht := Burst.site_fourth.tendsto_cofinite_zero
  have he := ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 / (N+1:ℝ)^4 by positivity))
  apply (eventually_cofinite.mp he).subset
  intro a ha
  change siteK a ≤ (N:ℝ) at ha
  exact not_lt_of_ge (one_div_le_one_div_of_le (pow_pos (siteK_pos a) 4)
    (pow_le_pow_left₀ (siteK_pos a).le (ha.trans (le_add_of_nonneg_right zero_le_one)) 4))

def sites (N : ℕ) := (finite_sites N).toFinset

theorem mem_sites {a : Site} {N : ℕ} : a ∈ sites N ↔ siteK a ≤ N := by
  simp only [sites,Set.Finite.mem_toFinset,Set.mem_setOf_eq]

theorem sites_mono {M N : ℕ} (h : M ≤ N) : sites M ⊆ sites N := fun _ ha =>
  mem_sites.mpr ((mem_sites.mp ha).trans (Nat.cast_le.mpr h))

theorem sites_zero : sites 0 = ∅ := by
  ext a
  simp [mem_sites,not_le.mpr (siteK_pos a)]

theorem sites_tendsto : Tendsto sites atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  have he : ∀ᶠ N : ℕ in atTop, ∀ a ∈ K, siteK a ≤ N := by
    apply (eventually_all_finset K).mpr
    intro a _
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  exact he.mono fun _ h _ ha => mem_sites.mpr (h _ ha)

private def coords (a : Site) : Flow.DeSitter.Triple × Fin 2 :=
  ((indices (idx a 0)).1.val,(indices (idx a 0)).2)

private theorem coords_inj : Function.Injective coords := by
  intro a b h
  have hi : indices (idx a 0) = indices (idx b 0) :=
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : Flow.DeSitter.Triple × Fin 2 => z.2) h)
  have hh := indices.injective hi
  exact Prod.ext (congrArg (fun z : TensorForm.Index => z.1) hh)
    (congrArg (fun z => z.2.1) hh)

private theorem coord_mem {N : ℕ} {a : Site} (ha : a ∈ sites N) :
    let U := Finset.Icc (-(N:ℤ)) (N:ℤ)
    coords a ∈ (U ×ˢ U ×ˢ U) ×ˢ (Finset.univ : Finset (Fin 2)) := by
  intro U
  let m := indices (idx a 0)
  let x := m.1.val
  have hn : freq m ≤ (N:ℝ) := by rw [indices_freq]; exact mem_sites.mp ha
  have he : freq m ^ 2 = (x.1:ℝ)^2 + (x.2.1:ℝ)^2 + (x.2.2:ℝ)^2 := freq_sq m
  have leg (k : ℤ) (h : (k:ℝ)^2 ≤ freq m^2) : k ∈ U := by
    have hle : |(k:ℝ)| ≤ (N:ℝ) := by
      apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
      rw [sq_abs]
      exact h.trans (pow_le_pow_left₀ (freq_pos m).le hn _)
    have hx : -(N:ℝ) ≤ (k:ℝ) ∧ (k:ℝ) ≤ (N:ℝ) := abs_le.mp hle
    apply Finset.mem_Icc.mpr
    exact_mod_cast hx
  refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨leg x.1 ?_,
    Finset.mem_product.mpr ⟨leg x.2.1 ?_,leg x.2.2 ?_⟩⟩,Finset.mem_univ _⟩
  all_goals linarith only [he,sq_nonneg (x.1:ℝ),sq_nonneg (x.2.1:ℝ),sq_nonneg (x.2.2:ℝ)]

theorem sites_count {N : ℕ} (hN : 0 < N) :
    ((sites N).card : ℝ) ≤ 54 * (N:ℝ)^3 := by
  let U := Finset.Icc (-(N:ℤ)) (N:ℤ)
  have hu : U.card ≤ 3*N := by rw [Int.card_Icc]; omega
  have hc : (sites N).card ≤ ((U ×ˢ U ×ˢ U) ×ˢ (Finset.univ : Finset (Fin 2))).card :=
    Finset.card_le_card_of_injOn coords (fun _ => coord_mem) coords_inj.injOn
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_fin] at hc
  have he : (sites N).card ≤ 54*N^3 := by
    calc
      _ ≤ (3*N) * (3*N * (3*N)) * 2 := hc.trans (by gcongr)
      _ = _ := by ring
  exact_mod_cast he

#print axioms sites_tendsto
#print axioms sites_count
end ADM.Quantum.HJ.TensorCubic.Loop
