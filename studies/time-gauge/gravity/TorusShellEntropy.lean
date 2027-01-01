import TorusShellEscape

/-! # The exponential sum forced by a concentrating family of physical states -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


/-- η is a squared radius in normalized chart units. -/
def leakage (h η : ℝ) (i : Site) :=
  Real.exp (-(η * LatticeAtlas.envelope (idx i 0)^2 / (h * (gain b i)^2)))

def total (h η : ℝ) (S : Finset Site) := ∑ i ∈ S, leakage b h η i

theorem total_nonneg (h η : ℝ) (S : Finset Site) : 0 ≤ total b h η S :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem attenuate (x : ↥neutral) (hx : ‖x‖ = 1) {h R : ℝ} (hh : 0 < h)
    (hR : 0 ≤ R) (S : Finset Site) (d : Site → Plane)
    {E : Set Labels} (he : MeasurableSet E)
    (ht : ∀ z ∈ E, ∀ i ∈ S, sqLength (selected b ρ z i - d i) ≤ R^2) :
    physical x h E ≤ Real.exp (-total b h (R^2) S) := by
  have hsub : E ⊆ test b ρ d (fun _ => R) S := ht
  refine (physical_mono x h he (test_meas b ρ d (fun _ => hR) S) hsub).trans
    ((husimi_bound b ρ x hx hh d (fun _ => hR) S).trans ?_)
  rw [total,← Finset.sum_neg_distrib,Real.exp_sum]
  refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
  · rw [exponent_eq b hh]
    exact factor_nonneg _
  rw [exponent,mul_pow]
  change 1 - leakage b h (R^2) i ≤ Real.exp (-leakage b h (R^2) i)
  linarith [Real.add_one_le_exp (-(leakage b h (R^2) i))]

theorem vanishing {f g : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 1))
    (hg : ∀ h > 0, 0 ≤ g h) (hfg : ∀ h > 0, f h ≤ Real.exp (-g h)) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun u => Real.exp (-g u)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hf tendsto_const_nhds
      (by filter_upwards [self_mem_nhdsWithin] with u hu using hfg u hu)
      (by filter_upwards [self_mem_nhdsWithin] with u hu using
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg u hu)))
  have ht := ((Real.continuousAt_log one_ne_zero).tendsto.comp h).neg
  simpa only [Function.comp_def,Real.log_exp,neg_neg,Real.log_one,neg_zero] using ht

theorem leakage_power {h η ξ : ℝ} (hh : 0 < h) {k : ℕ} (hk : ξ ≤ (k:ℝ)*η) (i : Site) :
    leakage b h η i ^ k ≤ leakage b h ξ i := by
  rw [leakage,leakage,← Real.exp_nat_mul,Real.exp_le_exp,mul_neg,
    neg_le_neg_iff,← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) (by positivity)

theorem leakage_le_total {h ξ : ℝ} {i : Site} (hi : i ∈ S) :
    leakage b h ξ i ≤ total b h ξ S :=
  Finset.single_le_sum (f:=leakage b h ξ) (fun _ _ => (Real.exp_pos _).le) hi

variable {B : ℝ → ScaleTT.Frame} {J : ℝ → Finset Site} {ξ η : ℝ}

/-- No bound on the growth of the widths is required to remove any fixed
finite set of exceptional low modes, provided one coarser test concentrates. -/
theorem finite_loss (hξ : 0 < ξ) (hη : 0 < η)
    (ht : Tendsto (fun h => total (B h) h ξ (J h)) (𝓝[>] 0) (𝓝 0)) (D : Finset Site) :
    Tendsto (fun h => total (B h) h η (D ∩ J h)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (ξ/η)
  have hk' : ξ ≤ (k:ℝ)*η := ((div_lt_iff₀ hη).mp hk).le
  have hk0 : k ≠ 0 := by intro he; subst k; simp at hk'; linarith
  have hs (i : Site) : Tendsto (fun h => if i ∈ J h then leakage (B h) h η i else 0)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (pow_pos hε k))] with h hh he
    rw [Real.dist_eq,sub_zero]
    split
    · rename_i hi
      rw [abs_of_pos (show 0 < leakage (B h) h η i from Real.exp_pos _)]
      by_contra! hf
      exact not_le.mpr he ((pow_le_pow_left₀ hε.le hf k).trans
        ((leakage_power (B h) hh hk' i).trans (leakage_le_total (B h) hi)))
    simpa using hε
  have he := tendsto_finset_sum (a:=fun _ : Site => (0:ℝ)) D (fun i _ => hs i)
  simp only [Finset.sum_const_zero] at he
  simpa only [total,Finset.sum_ite_mem] using he

#print axioms attenuate
#print axioms finite_loss

end ADM.Quantum.AntiWick.Infinite.Shell
