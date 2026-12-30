import ModularTime.MemoryLevels

/-! The input of the certificate is the list of compressed blocks.
v i is twice the trace norm of the coherence in the original block. -/
namespace ModularTime.Coordination
open Real Finset
noncomputable section

structure Compressed (n : ℕ) where
  r : ℝ
  s : ℝ
  a : ℕ → ℝ
  b : ℕ → ℝ
  v : ℕ → ℝ
  w : ℕ → ℝ
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  gap0 : ∀ i ∈ range n, 0 ≤ w i
  square : ∀ i ∈ range n, (w i)^2 = (a i - b i)^2+(v i)^2
  bound : ∀ i ∈ range n, w i ≤ a i+b i
  unit : r+s+∑ i ∈ range n, (a i+b i) = 1

namespace Compressed
variable {n : ℕ} (σ : Compressed n) (ρ : ProductLaw n)

def price := rel σ.r ρ.R + rel σ.s ρ.S +
  ∑ i ∈ range n, block (σ.a i) (σ.b i) (σ.w i) (ρ.A i) (ρ.B i)

theorem certificate {t v : ℝ} (hn : 0 < n) (ht : 0 < t)
    (data : v ≤ ∑ i ∈ range n, σ.v i) :
    v*t-log (finiteZ n t) ≤ σ.price ρ := by
  let M := finiteZ n t
  have p : 0 < M := finiteZ_pos hn ht
  have h := sum_le_sum (s := range n) (fun i hi =>
    exchange (A := ρ.A i) (B := ρ.B i) (σ.gap0 i hi) (σ.square i hi) (σ.bound i hi) p t)
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul,← Finset.sum_div] at h
  have z := (div_le_one p).mpr (ρ.finite_bound ht)
  rw [add_div, add_div] at z
  have a := single σ.r0 ρ.R0 p 0
  have b := single σ.s0 ρ.S0 p 0
  simp only [add_zero,exp_zero,mul_one] at a b
  unfold price
  change v*t-log M ≤ _
  linarith only [a,b,z,h,mul_le_mul_of_nonneg_right data ht.le,σ.unit,
    congrArg (fun x => x*log M) σ.unit]

private theorem normalized (n : ℕ) {t : ℝ} (ht : 0 < t) :
    finiteZ n t = cosh t *
      (1-(1-(sinh t/cosh t)/t)*(1-Path.root n)) := by
  have hc := cosh_pos t
  unfold finiteZ
  field_simp
  ring

private theorem dual (t : ℝ) :
    (sinh t/cosh t)*t-log (cosh t) = binary (sinh t/cosh t) := by
  have hc := cosh_pos t
  have p : 1+sinh t/cosh t = exp t/cosh t := by rw [← cosh_add_sinh,add_div,div_self hc.ne']
  have q : 1-sinh t/cosh t = exp (-t)/cosh t := by rw [← cosh_sub_sinh,sub_div,div_self hc.ne']
  unfold binary en
  rw [p,q,log_div (exp_pos _).ne' hc.ne',log_div (exp_pos _).ne' hc.ne',log_exp,log_exp,← p,← q]
  ring

theorem correction {t v : ℝ} (hn : 0 < n) (ht : 0 < t)
    (data : v ≤ ∑ i ∈ range n, σ.v i) (tune : v = sinh t/cosh t) :
    binary v - log (1-(1-v/t)*(1-Path.root n)) ≤ σ.price ρ := by
  have z := σ.certificate ρ hn ht data
  have p := finiteZ_pos hn ht
  rw [normalized n ht,← tune] at p z
  have a := pos_of_mul_pos_right p (cosh_pos t).le
  rw [log_mul (cosh_pos _).ne' a.ne',sub_add_eq_sub_sub] at z
  have u := dual t
  rw [← tune] at u
  rwa [u] at z

end Compressed
end
end ModularTime.Coordination
