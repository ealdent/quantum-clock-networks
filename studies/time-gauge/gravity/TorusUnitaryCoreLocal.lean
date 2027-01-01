import TorusUnitaryCoreIterate

/-! # A common convergence interval for every finite occupation level. -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Core
attribute [local instance] Path.realE
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a M d : ℝ} {l : Filter ι}

variable {D : Scale E a} {A : ι → Path E} {κ : ι → ℝ}

def radius (D : Scale E a) := min 1 (1 / (6 * D.C * Real.exp 1))

omit [CompleteSpace E] in
theorem radius_pos (D : Scale E a) : 0 < radius D := by
  have := D.pos
  unfold radius
  positivity

omit [CompleteSpace E] in
theorem term_bound (D : Scale E a) {n k : ℕ} (hn : n+1 ≤ k) {r : ℝ}
    (hr : 0 ≤ r) (hd : r ≤ radius D) :
    term (D.C*((n:ℝ)+2*k+1)) k r ≤ 2 * (1/2:ℝ)^k := by
  have hp := D.pos
  have he := Real.exp_pos 1
  have hc : 6 * D.C * Real.exp 1 > 0 := by positivity
  refine geometric (by positivity) hr _ ?_
  have q : (n:ℝ)+1 ≤ k := by exact_mod_cast hn
  have h := (le_div_iff₀ hc).mp (hd.trans (min_le_right _ _))
  have hcs : 0 ≤ D.C * r * Real.exp 1 := by positivity
  linarith only [mul_le_mul_of_nonneg_right q hcs,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)]

theorem near (ha : Agrees D A κ l) {n : ℕ} {x : E} (hx : D.cap n x)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in l ×ˢ l, ∀ s t, |s| ≤ a → |t| ≤ a → |t-s| ≤ radius D →
      ‖(A p.1).U (κ p.1) s t x - (A p.2).U (κ p.2) s t x‖ < ε := by
  let η := ε / (2 * (‖x‖ + 1))
  have hη : 0 < η := by unfold η; positivity
  have hh : Tendsto (fun k : ℕ => 2 * (1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2:ℝ)) (by norm_num)).const_mul 2
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop (n+1)).and (hh.eventually (gt_mem_nhds hη))).exists
  filter_upwards [iterate ha k n le_rfl hη] with p hp s t hs ht hd
  refine (hp x hx s t hs ht (hd.trans (min_le_left _ _))).trans_lt ?_
  have hc := (term_bound D hk (abs_nonneg _) hd).trans (le_of_lt hk')
  have heq : η * (2 * (‖x‖+1)) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg x),heq,hη]
#print axioms radius_pos
#print axioms term_bound
#print axioms near

end Core

end ADM.Quantum.TorusUnitary
