import ModularTime.AreaHistorySeries

/-! The minimum occupation at weight p_c-1 has a linear dependence
on a small separation. Sum an explicit quadratic mode remainder. -/
noncomputable section
namespace ModularTime.Gowdy.History
open Real Finset Set Filter
open scoped Topology
set_option maxHeartbeats 1200000

variable {I : Type*} [Fintype I] {p : I → ℝ} {A : I → Cov}

theorem base_quadratic (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hA : ∀ i, (A i).ground) :
    spread p A / 2 - base p A = base p A ^ 2 / 4 := by
  have h : mass p A ^ 2 = (mix p A).det :=
    Real.sq_sqrt (zero_le_one.trans (mix_phys hp hs hA).2)
  rw [spread_eq hs,base]
  linarith only [h]

def ansatz (x a : ℝ) (n : ℕ) := 2*a*(sin (n*x)^2/(n:ℝ)^2)

/-- Index zero is the zero summand. All bounds apply to the actual
weighted modal contributions, after the minimum is taken. -/
theorem sum_error {x a C : ℝ} (hx : x ∈ Icc (0:ℝ) π) (f : ℕ → ℝ)
    (h : ∀ n, |f n - ansatz x a n| ≤ C*x^2*(1/(n:ℝ)^2)) :
    Summable f ∧ |(∑' n, f n) - a*x*(π-x)| ≤ C*x^2*(π^2/6) := by
  have hf : HasSum (ansatz x a) (a*x*(π-x)) := by
    rw [show a*x*(π-x) = 2*a*(x*(π-x)/2) by ring]
    exact (sin_cost hx).mul_left _
  have hs := hasSum_zeta_two.mul_left (C*x^2)
  have hh : Summable (fun n => f n - ansatz x a n) :=
    .of_norm_bounded hs.summable (fun n => by rw [Real.norm_eq_abs]; exact h n)
  have hg : Summable f := by
    simpa only [sub_add_cancel] using hh.add hf.summable
  have he := (norm_tsum_le_tsum_norm hh.norm).trans
    (hh.norm.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact h n) hs.summable)
  rw [(hg.hasSum.sub hf).tsum_eq,hs.tsum_eq, Real.norm_eq_abs] at he
  exact ⟨hg,he⟩

theorem cusp {a : ℝ → ℝ} {k C : ℝ} (f : ℝ → ℕ → ℝ)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 k))
    (h : ∀ᶠ x in 𝓝[>] 0, ∀ n, |f x n - ansatz x (a x) n| ≤ C*x^2*(1/(n:ℝ)^2)) :
    Tendsto (fun x => (∑' n, f x n)/x) (𝓝[>] 0) (𝓝 (k*π)) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun x => a x*(π-x)) (𝓝[>] 0) (𝓝 (k*π)) := by
    simpa only [sub_zero] using ha.mul (tendsto_const_nhds (x:=π) |>.sub hx)
  have h2 : Tendsto (fun x => C*x*(π^2/6)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hx.const_mul C).mul_const (π^2/6)
  have ht : ∀ᶠ x in 𝓝[>] 0, a x*(π-x) - C*x*(π^2/6) ≤ (∑' n, f x n)/x ∧
        (∑' n, f x n)/x ≤ a x*(π-x) + C*x*(π^2/6) := by
    filter_upwards [h, eventually_mem_nhdsWithin,
      hx.eventually (eventually_lt_nhds pi_pos)] with x hs hd hu
    have hp : 0 < x := hd
    have hv := abs_le.mp (sum_error ⟨hp.le,hu.le⟩ (f x) hs).2
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [hv.1,hv.2]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _
    (ht.mono (fun _ h => h.1)) (ht.mono (fun _ h => h.2))
  · simpa only [sub_zero] using h1.sub h2
  · simpa only [add_zero] using h1.add h2

theorem equal_instants {C : ℝ} (f : ℝ → ℕ → ℝ)
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ n,
      |f x n - ansatz x (1/(128*(1+x)^3)) n| ≤ C*x^2*(1/(n:ℝ)^2)) :
    Tendsto (fun x => (∑' n, f x n)/x) (𝓝[>] 0) (𝓝 (π/128)) := by
  rw [show π/128 = 1/128*π by ring]
  apply cusp (a:=fun x => 1/(128*(1+x)^3)) f _ h
  have ha : ContinuousAt (fun x : ℝ => 1/(128*(1+x)^3)) 0 := by fun_prop (disch := norm_num)
  simpa using ha.continuousWithinAt (s:=Ioi 0) |>.tendsto

end ModularTime.Gowdy.History
