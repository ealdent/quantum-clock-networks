import SplitDispersionBase

/-! # Extracting the actual homogeneous coefficient from a factored affine response -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
variable {n : ℕ}

private theorem cancel_t {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ t : ℝ, t * f t = t * g t) (t : ℝ) : f t = g t := by
  have he (s : ℝ) (hs : s ≠ 0) := mul_left_cancel₀ hs (h s)
  by_cases ht : t = 0
  · subst t
    have hh : f =ᶠ[𝓝[≠] (0:ℝ)] g := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact he s hs
    exact tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hh)
      (hg.tendsto.mono_left nhdsWithin_le_nhds)
  exact he t ht

private theorem peel (a : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    ∑ k ∈ range (m+1), t^k * a k = a 0 + t * ∑ k ∈ range m, t^k * a (k+1) := by
  rw [sum_range_succ',pow_zero,one_mul,add_comm,Finset.mul_sum]
  exact congrArg (a 0 + ·) (sum_congr rfl fun k _ => by rw [pow_succ',mul_assoc])

/-- No degree bound or separate zero and linear cancellation hypotheses are needed. -/
theorem quadratic_of_line {ι : Type} (P : Block ι) (z w : ι → ℝ) {f : ℝ → ℝ}
    (hf : ContinuousAt f 0) (h : ∀ t, P.eval (line z w t) = t^2 * f t) :
    (FlatPair.degree z 2 P).eval w = f 0 := by
  let K := P.terms.sup fun i => (P.w i).length
  have hk : P.On (fun l => l.length ≤ K + 2) :=
    fun i hi _ => (Finset.le_sup (f := fun j => (P.w j).length) hi).trans (Nat.le_add_right _ _)
  let a (k : ℕ) := (FlatPair.degree z k P).eval w
  let b (t : ℝ) := ∑ k ∈ range (K + 1), t^k * a (k+2)
  have hb : ContinuousAt b 0 := by unfold b; fun_prop
  have h₀ (t : ℝ) : a 0 + t * (a 1 + t * b t) = t^2 * f t := by
    have hp : ∑ k ∈ range (K+2+1), t^k * a k = t^2 * f t :=
      (degree_eval hk z t w).symm.trans (h t)
    rw [peel a,peel (fun k => a (k+1))] at hp
    exact hp
  have ha : a 0 = 0 := by simpa using h₀ 0
  have h₁ : ∀ t, a 1 + t * b t = t * f t := by
    refine cancel_t (by fun_prop) (by fun_prop) ?_
    intro t
    simpa only [ha,zero_add,sq,mul_assoc] using h₀ t
  have hc : a 1 = 0 := by simpa using h₁ 0
  have h₂ : ∀ t, b t = f t := cancel_t hb hf fun t => by simpa only [hc,zero_add] using h₁ t
  have hp := h₂ 0
  unfold b at hp
  rw [peel (fun k => a (k+2)),zero_mul,add_zero] at hp
  exact hp

#print axioms quadratic_of_line
end ADM.Split.Dispersion
