import Mellin

/-! One interval-independent sequence. At stage n the first n+1 Euler
jets are controlled together on [1/(n+1), n+1]. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin

open Filter Set Metric
open scoped NNReal Topology Polynomial
set_option maxHeartbeats 500000

private theorem stage (α : ℂ) (n : ℕ) :
    ∃ P : ℕ →₀ ℂ, ∀ k ≤ n, ∀ x ∈ Icc (1 / ((n:ℝ)+1)) ((n:ℝ)+1),
      dist (α^k * Complex.exp (α * (Real.log x:ℂ))) (jet P k x) < 1 / ((n:ℝ)+1) := by
  have hp : 0 < 1 / ((n:ℝ)+1) := by positivity
  have he : 1 / ((n:ℝ)+1) ≤ (n:ℝ)+1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨F,hF⟩ := approximate α hp he
  have h : ∀ᶠ i in atTop, ∀ k ∈ Finset.range (n+1),
      ∀ x ∈ Icc (1 / ((n:ℝ)+1)) ((n:ℝ)+1),
      dist (α^k * Complex.exp (α * (Real.log x:ℂ))) (jet (F i) k x) < 1 / ((n:ℝ)+1) :=
    (eventually_all_finset _).mpr fun k _ => Metric.tendstoUniformlyOn_iff.mp (hF k) _ hp
  obtain ⟨i,hi⟩ := h.exists
  exact ⟨F i,fun k hk => hi k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩

def approximants (α : ℂ) (n : ℕ) : ℕ →₀ ℂ := (stage α n).choose

theorem stage_bound (α : ℂ) {n k : ℕ} (hk : k ≤ n) {x : ℝ}
    (hx : x ∈ Icc (1 / ((n:ℝ)+1)) ((n:ℝ)+1)) :
    dist (α^k * Complex.exp (α * (Real.log x:ℂ)))
      ((approximants α n).sum (fun j c => c * (j:ℂ)^k * (x:ℂ)^j)) < 1 / ((n:ℝ)+1) :=
  (stage α n).choose_spec k hk x hx

theorem uniform (α : ℂ) {a b : ℝ} (ha : 0 < a) (k : ℕ) :
    TendstoUniformlyOn
      (fun n (x : ℝ) => (approximants α n).sum (fun j c => c * (j:ℂ)^k * (x:ℂ)^j))
      (fun x : ℝ => α^k * Complex.exp (α * (Real.log x:ℂ))) atTop (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have e := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : ∀ᶠ n : ℕ in atTop, b ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)
  filter_upwards [eventually_ge_atTop k,hb,e.eventually (gt_mem_nhds ha),
      e.eventually (gt_mem_nhds hε)] with n hn hn' hna hnε x hx
  exact lt_trans (stage_bound α hn ⟨hna.le.trans hx.1, hx.2.trans (by linarith)⟩) hnε

theorem approximate_global (α : ℂ) :
    ∃ F : ℕ → ℕ →₀ ℂ, ∀ {a b : ℝ}, 0 < a → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun n (x : ℝ) => (F n).sum (fun j c => c * (j:ℂ)^k * (x:ℂ)^j))
        (fun x : ℝ => α^k * Complex.exp (α * (Real.log x:ℂ))) atTop (Set.Icc a b) :=
  ⟨approximants α,fun {_ _} => uniform α⟩

#print axioms stage_bound
#print axioms uniform
#print axioms approximate_global
end ADM.Quantum.Response.Mellin
