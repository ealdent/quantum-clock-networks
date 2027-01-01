import SliceWeylPulseCut

/-! # The finite number cutoffs converge uniformly on bounded times and number sectors -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse
open Filter Set
open Bounded
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {n N : ℕ} {a b : Mode → ℂ} {x : Core}

variable (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)

def series (t : ℝ) (x : Core) : Space :=
  ∑' k, coefficient (Complex.I * (t:ℂ)) k • embed ((radiation a ha h0 ^ k) x)

private def delta (k : ℕ) (p : ℕ × ℝ × Core) : Space :=
  coefficient (Complex.I * (p.2.1:ℂ)) k • (B p.1 a ha h0 ^ k) (embed p.2.2) -
  coefficient (Complex.I * (p.2.1:ℂ)) k • embed ((radiation a ha h0 ^ k) p.2.2)

private theorem delta_sum (N : ℕ) (t : ℝ) (x : Core) :
    HasSum (fun k => delta ha h0 k (N,t,x))
      (kick t (B N a ha h0) (embed x) - series ha h0 t x) :=
  (cutoff_series ha h0 N t (embed x)).sub (entire ha h0 _ x).of_norm.hasSum

private theorem term_le {t T R : ℝ} {k : ℕ} {v : Space} (ht : |t| ≤ T)
    (hR : ‖embed x‖ ≤ R) (hv : ‖v‖ ≤ growth (mass a) n k * ‖embed x‖) :
    ‖coefficient (Complex.I * (t:ℂ)) k • v‖ ≤
      |T| ^ k / (k.factorial:ℝ) * growth (mass a) n k * |R| := by
  rw [norm_smul,coefficient_norm,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_assoc]
  refine mul_le_mul ?_ (hv.trans (mul_le_mul_of_nonneg_left (hR.trans (le_abs_self R))
    (growth_nonneg _ _ _))) (norm_nonneg _) (by positivity)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ht.trans (le_abs_self T)) _)
    (by positivity)

/-- Uniform on each bounded ball of each finite particle sector, with no
restriction on the momentum support. -/
theorem cap_limit (n : ℕ) (T R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ T → ∀ x : Core, Below n x → ‖embed x‖ ≤ R →
      ‖kick t (B N a ha h0) (embed x) - series ha h0 t x‖ < ε := by
  let S : Set (ℕ × ℝ × Core) :=
    {p | |p.2.1| ≤ T ∧ Below n p.2.2 ∧ ‖embed p.2.2‖ ≤ R}
  have hs := (growth_sum (mass a) n |T| (abs_nonneg _)).mul_right |R|
  have hu := tendstoUniformlyOn_tsum_nat (f := delta ha h0) (s := S) (hs.add hs) (by
    rintro k ⟨N,t,x⟩ ⟨ht,hx,hR⟩
    exact (norm_sub_le _ _).trans (add_le_add (term_le ht hR (cutoff_norm ha h0 N hx k))
      (term_le ht hR (power_norm ha h0 hx k))))
  obtain ⟨L,hL⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε he).exists
  filter_upwards [eventually_ge_atTop (n+L)] with N hn t ht x hx hR
  have hzero : ∑ k ∈ Finset.range L, delta ha h0 k (N,t,x) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkl := Finset.mem_range.mp hk
    simp only [delta,cutoff_exact ha h0 hx k (N:=N) (by omega),sub_self]
  have hd := hL (N,t,x) ⟨ht,hx,hR⟩
  rwa [hzero,dist_zero_right,(delta_sum ha h0 N t x).tsum_eq] at hd

theorem cutoff_distance (N : ℕ) (t : ℝ) (x y : Space) :
    dist (kick t (B N a ha h0) x) (kick t (B N a ha h0) y) = dist x y := by
  rw [dist_eq_norm,← map_sub,kick_norm t (B_sa N ha h0),dist_eq_norm]

theorem converges (t : ℝ) (v : Space) :
    ∃ y : Space, Tendsto (fun N => kick t (B N a ha h0) v) atTop (𝓝 y) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr ?_)
  intro ε he
  have he4 : 0 < ε/4 := by positivity
  obtain ⟨x,hx⟩ := core_dense.exists_dist_lt v he4
  obtain ⟨n,hn⟩ := has_cap x
  obtain ⟨L,hL⟩ := eventually_atTop.1 (cap_limit ha h0 n |t| ‖embed x‖ he4)
  have small (N : ℕ) (hN : L ≤ N) :
      dist (kick t (B N a ha h0) v) (series ha h0 t x) < ε/2 := by
    refine (dist_triangle _ (kick t (B N a ha h0) (embed x)) _).trans_lt ?_
    rw [cutoff_distance,dist_eq_norm (kick _ _ (embed x))]
    linarith [hL N hN t le_rfl x hn le_rfl]
  refine ⟨L,fun M hM N hN => (dist_triangle _ (series ha h0 t x) _).trans_lt ?_⟩
  rw [dist_comm (series ha h0 t x)]
  linarith [small M hM,small N hN]

#print axioms cap_limit
#print axioms converges

end ADM.Slice.Tidal.Fock.Pulse
