import HalfLapseWeight

/-! # Ultralocal lapses for every signed dyadic density weight -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

theorem DensityFactor.lapse_ultra {F : L} {r : ℝ} (h : DensityFactor F r) (N : R) :
    Ultralocal (region.constant N * F) := by
  intro z a u
  rw [Region.velocity_mul,Region.velocity_const,zero_mul,zero_add,Region.velocity_mul,
    Region.velocity_const,zero_mul,zero_add,h.ultra z a u,mul_left_comm]

theorem lapse_ultra (N : R) : Ultralocal (lapse N) := factor_density.lapse_ultra N

theorem whole_ultra (N : R) : Ultralocal (region.constant N * metric.w) :=
  reciprocal_density.lapse_ultra N

def DensityPositive (F : L) := ∀ z x, 0 < eval x (region.read z F)

theorem DensityFactor.sqrt {F : L} {r : ℝ} (h : DensityFactor F r) (p : DensityPositive F) :
    ∃ B : L, DensityFactor B (r/2) ∧ DensityPositive B ∧ B^2 = F := by
  refine ⟨F * region.invRoot F p, ?_, ?_, ?_⟩
  · rw [show r/2 = r + -r/2 by ring]
    exact h.mul (h.invRoot p)
  · intro z x
    rw [map_mul,map_mul,Region.read_root,Density.root_eval (p z)]
    exact mul_pos (p z x) (inv_pos.mpr (Real.sqrt_pos.mpr (p z x)))
  · apply region.extForm
    intro z
    apply eval_ext
    intro x
    rw [map_pow,map_mul,map_pow,map_mul,Region.read_root,Density.root_eval (p z),
      mul_pow,inv_pow,Real.sq_sqrt (p z x).le,pow_two,mul_assoc,mul_inv_cancel₀ (p z x).ne',mul_one]

theorem DensityFactor.dyadic {F : L} {r : ℝ} (h : DensityFactor F r) (p : DensityPositive F)
    (k n : ℕ) :
    ∃ B : L, DensityFactor B (k*r / 2^n) ∧ DensityPositive B ∧ B^(2^n:ℕ) = F^k := by
  induction n with
  | zero =>
    refine ⟨F^k,by rw [pow_zero,div_one]; exact h.pow k,?_,by rw [pow_zero,pow_one]⟩
    intro z x
    rw [map_pow,map_pow]
    exact pow_pos (p _ _) _
  | succ n ih =>
    obtain ⟨G,hg,pg,eg⟩ := ih
    obtain ⟨B,hb,pb,eb⟩ := hg.sqrt pg
    refine ⟨B,?_,pb,?_⟩
    · rw [show (k:ℝ)*r/2^(n+1) = (k:ℝ)*r/2^n/2 by rw [pow_succ]; ring]
      exact hb
    · rw [pow_succ',pow_mul,eb,eg]

theorem dyadic_lapse (k n : ℕ) :
    ∃ F : L, DensityFactor F ((k:ℝ) / 2^n) ∧ DensityPositive F ∧ F^(2^n:ℕ) = metric.w^k := by
  have p : DensityPositive metric.w := by
    intro z x
    rw [← factor_sq,map_pow,map_pow]
    exact pow_pos (factor_pos z x) 2
  simpa only [mul_one] using reciprocal_density.dyadic p k n

theorem dyadic_negative (k n : ℕ) :
    ∃ F : L, DensityFactor F (-(k:ℝ) / 2^n) ∧ DensityPositive F ∧ F^(2^n:ℕ) = metric.v^k := by
  have p : DensityPositive metric.v := by
    intro z x
    rw [read_v]
    exact g_positive z x
  simpa only [mul_neg,mul_one] using volume_density.dyadic p k n

#print axioms lapse_ultra
#print axioms whole_ultra
#print axioms DensityFactor.sqrt
#print axioms DensityFactor.dyadic
#print axioms dyadic_lapse
#print axioms dyadic_negative
end ADM.Quantum.Half
