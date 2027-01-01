import GowdyCrossContraction

/-! # Uniform convergence on the entire periodic strip from geometric differences -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real
variable {u v w : Bundle} {l r s B D K : ℝ}

def Converges (l r : ℝ) (u : ℕ → Bundle) (v : Bundle) :=
  ∀ i, TendstoUniformlyOn (fun n => u n i) (v i) atTop (Icc l r ×ˢ Set.univ)

theorem Converges.point {z : ℕ → Bundle} (h : Converges l r z u) (i : Face)
    {t : ℝ} (ht : t ∈ Icc l r) (x : ℝ) :
    Tendsto (fun n => z n i (t,x)) atTop (𝓝 (u i (t,x))) :=
  (h i).tendsto_at ⟨ht,mem_univ _⟩

theorem Converges.strip {z : ℕ → Bundle} (h : Converges l r z u)
    (hz : ∀ n, OnStrip (z n) l r) : OnStrip u l r where
  cont i := (h i).continuousOn (Eventually.of_forall fun n => (hz n).cont i)
  periodic i _ ht x := tendsto_nhds_unique
    ((h.point i ht (x+2*π)).congr' (Eventually.of_forall fun n => periodic_at (hz n) i ht x))
    (h.point i ht x)

theorem Converges.bound {z : ℕ → Bundle} (h : Converges l r z u)
    (hz : ∀ n, BoundedBy (z n) l r B) : BoundedBy u l r B :=
  fun i t x ht => le_of_tendsto (h.point i ht x).abs
    (Eventually.of_forall fun n => hz n i t x ht)

theorem half_limit (D : ℝ) :
    Tendsto (fun n : ℕ => D * (1/2:ℝ)^n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul D

theorem near_limit {z : ℕ → Bundle} (hd : 0 ≤ D)
    (hn : ∀ n : ℕ, Near l r s K (D * (1/2:ℝ)^n) (z n) (z (n+1))) :
    ∃ y, Converges l r z y ∧
      ∀ n : ℕ, Near l r s K (2*D * (1/2:ℝ)^n) (z n) y := by
  have hstep (i : Face) (t x : ℝ) (ht : t ∈ Icc l r) (n : ℕ) :
      dist (z n i (t,x)) (z (n+1) i (t,x)) ≤ D * envelope K s t * (1/2:ℝ)^n := by
    rw [Real.dist_eq,mul_right_comm]
    exact hn n i t x ht
  have hc (i : Face) (t x : ℝ) (ht : t ∈ Icc l r) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2:ℝ)
      (D * envelope K s t) (f := fun n => z n i (t,x)) (by norm_num) (hstep i t x ht))
  choose! v hv using hc
  let y : Bundle := fun i p => v i p.1 p.2
  have htail (n : ℕ) : Near l r s K (2*D * (1/2:ℝ)^n) (z n) y := by
    intro i t x ht
    rw [← Real.dist_eq]
    refine (dist_le_of_le_geometric_of_tendsto (1/2:ℝ) (D * envelope K s t)
      (f := fun m => z m i (t,x)) (by norm_num) (hstep i t x ht) (hv i t x ht) n).trans ?_
    exact le_of_eq (by ring)
  refine ⟨y,?_,htail⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn
    (envelope_cont K s).continuousOn
  intro i
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(half_limit (2*D*M)).eventually (gt_mem_nhds hε)] with n hn'
  rintro ⟨t,x⟩ ht
  rw [dist_comm,Real.dist_eq]
  refine (htail n i t x ht.1).trans_lt (lt_of_le_of_lt ?_ hn')
  rw [mul_right_comm (2*D) M]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM t ht.1)

#print axioms Converges.point
#print axioms Converges.strip
#print axioms Converges.bound
#print axioms half_limit
#print axioms near_limit

end ADM.Gowdy.Cross.Char
