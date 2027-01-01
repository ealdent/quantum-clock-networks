import ModularTime.AreaLocalInfimum

/-! Sharp quadratic coefficient at the overlap threshold, and a
version for gap and inverse moment varying with the cutoff. -/
noncomputable section
namespace ModularTime.Gowdy.LocalClock
open Real Filter Set Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1050000
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {A B : H →ₗ[ℝ] K} {p q s M g c : ℝ}

theorem scaled_sandwich (F : Band A B M g) (G : Band B A M g) (D : Contact A B c)
    (hp : 0 < p) (hq : 0 < q) (ht : p+q=1) (hs : 0 < s)
    (hm : 0 < M) (hg : 0 < g) (hc : 0 ≤ c) (hr : c+s ≤ 1) (hl : 2*s ≤ M*g) :
    ratio p q s M (sInf (costs A B p q (c+s))) ∈
        Icc (1-√(p*q)*(s/(M*g))) ((1+2*(s/(M*g)))^2) := by
  rw [← mul_div_assoc]
  have hh := sandwich F G D hp hq ht hs hm hg hc hr hl
  rwa [mul_comm g M] at hh

theorem gapped_limit (F : Band A B M g) (G : Band B A M g) (D : Contact A B c)
    (hp : 0 < p) (hq : 0 < q) (ht : p+q=1)
    (hm : 0 < M) (hg : 0 < g) (hc : 0 ≤ c) (hr : c < 1) :
    Tendsto (fun t : ℝ => ratio p q t M (sInf (costs A B p q (c+t))))
      (𝓝[>] 0) (𝓝 1) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hid.div_const (M*g)
  rw [zero_div] at h
  have hi := (h.const_mul √(p*q)).const_sub 1
  have hu := ((h.const_mul 2).const_add 1).pow 2
  norm_num at hi hu
  have hf : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ratio p q t M (sInf (costs A B p q (c+t))) ∈
        Icc (1-√(p*q)*(t/(M*g))) ((1+2*(t/(M*g)))^2) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hr)),
      mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show 0 < M*g/2 by positivity))] with t h0 h1 h2
    exact scaled_sandwich F G D hp hq ht h0 hm hg hc (by linarith) (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hi hu
    (hf.mono fun _ hn => hn.1) (hf.mono fun _ hn => hn.2)

theorem moving_gap {s M g c : ℕ → ℝ} {A B : ℕ → H →ₗ[ℝ] K}
    (F : ∀ n, Band (A n) (B n) (M n) (g n))
    (G : ∀ n, Band (B n) (A n) (M n) (g n))
    (D : ∀ n, Contact (A n) (B n) (c n))
    (hp : 0 < p) (hq : 0 < q) (ht : p+q=1)
    (hm : ∀ n, 0 < M n) (hg : ∀ n, 0 < g n)
    (hc : ∀ n, 0 ≤ c n) (hs : ∀ n, 0 < s n)
    (hr : ∀ᶠ n in atTop, c n+s n ≤ 1)
    (hd : Tendsto (fun n => s n/(M n*g n)) atTop (𝓝 0)) :
    Tendsto (fun n => ratio p q (s n) (M n)
      (sInf (costs (A n) (B n) p q (c n+s n)))) atTop (𝓝 1) := by
  have hi := (hd.const_mul √(p*q)).const_sub 1
  have hu := ((hd.const_mul 2).const_add 1).pow 2
  norm_num at hi hu
  have hf : ∀ᶠ n in atTop, ratio p q (s n) (M n)
      (sInf (costs (A n) (B n) p q (c n+s n))) ∈
        Icc (1-√(p*q)*(s n/(M n*g n))) ((1+2*(s n/(M n*g n)))^2) := by
    filter_upwards [hr,hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
      with n hn h
    have h' := (div_lt_iff₀ (mul_pos (hm n) (hg n))).mp h
    exact scaled_sandwich (F n) (G n) (D n) hp hq ht (hs n)
      (hm n) (hg n) (hc n) hn (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hi hu
    (hf.mono fun _ hn => hn.1) (hf.mono fun _ hn => hn.2)

end ModularTime.Gowdy.LocalClock
