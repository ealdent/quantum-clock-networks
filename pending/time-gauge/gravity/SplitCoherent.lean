import SplitCoherentStep

/-! # Local evaluation of homogeneous metric symbols by vacuum pairings -/
noncomputable section
namespace ADM.Split.FlatPair.Coherent
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

private theorem slots_const {ι : Type} (l : List ι) (c : ℂ) :
    slots l (fun _ _ => c) = (l.length : ℂ) * c := by
  induction l with
  | nil => simp
  | cons a l ih => rw [slots_cons, ih, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

private theorem selected {ι : Type} (z : ι → ℝ) {b : ι} {s m : List ι}
    (h : (b,s) ∈ cuts m) : s.length + 1 = m.length ∧ mono z m = z b * mono z s := by
  obtain ⟨u,v,rfl,rfl⟩ := cut_iff.mp h
  constructor
  · rw [List.length_append, List.length_append, List.length_cons, add_assoc]
  rw [mono_append, mono_append, mono_cons]
  ring

theorem reproduces_word (z : Raw n) (hz : ∀ a, z a ≠ 0 → a.2.2 = false)
    (k : ℕ) (m : List (Addr n Slot)) (hl : m.length = k) (hf : cold m) :
    Grid.gram ((power z k).wick (Fock n) 1) ((Fock n).W m 1) =
      ((k.factorial * (count n/2)^k * mono z m : ℝ) : ℂ) := by
  induction k generalizing m with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl]
    simp [power, mono]
  | succ k ih =>
    rw [power, probe_step z hz _ m hf]
    calc
      _ = slots m (fun _ _ => ((k.factorial * (count n/2)^(k+1) * mono z m : ℝ) : ℂ)) := by
        apply slots_congr
        intro b s hs
        obtain ⟨he, hm⟩ := selected z hs
        have hc : cold s := fun a ha => hf a ((cut_info hs).2.2 a ha)
        rw [ih s (Nat.succ.inj (he.trans hl)) hc, hm, pow_succ]
        push_cast
        ring
      _ = _ := by
        rw [slots_const, hl, Nat.factorial_succ]
        push_cast
        ring

/-- Exact evaluation, including multiplicities, zero coefficients and
the empty word. The argument needs no separation between probe sites. -/
theorem reproduces (z : Raw n) (hz : ∀ a, z a ≠ 0 → a.2.2 = false)
    (k : ℕ) (P : Chart n Slot) (hl : P.On (fun l => l.length = k)) (hf : P.On cold) :
    Grid.gram ((power z k).wick (Fock n) 1) (P.wick (Fock n) 1) =
      ((k.factorial * (count n/2)^k * P.eval z : ℝ) : ℂ) := by
  have he : P.wick (Fock n) = ∑ i ∈ P.terms, (P.c i : ℂ) • (Fock n).W (P.w i) := rfl
  rw [he, Wave.gram_sum, Block.eval, Finset.mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  by_cases hc : P.c i = 0
  · simp [hc]
  rw [reproduces_word z hz k _ (hl i hi hc) (hf i hi hc)]
  push_cast
  ring

theorem power_gram (z y : Raw n) (hz : ∀ a, z a ≠ 0 → a.2.2 = false)
    (hy : ∀ a, y a ≠ 0 → a.2.2 = false) (k : ℕ) :
    Grid.gram ((power z k).wick (Fock n) 1) ((power y k).wick (Fock n) 1) =
      ((k.factorial * (count n/2)^k * (∑ a, y a * z a)^k : ℝ) : ℂ) := by
  rw [reproduces z hz k _ (power_length y k) (power_cold y hy k), power_eval]

theorem power_norm_sq (z : Raw n) (hz : ∀ a, z a ≠ 0 → a.2.2 = false) (k : ℕ) :
    ‖Finite.embed ((power z k).wick (Fock n) 1)‖^2 =
      k.factorial * (count n/2)^k * (∑ a, z a ^ 2)^k := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), Finite.realizes.inner,
    power_gram z z hz hz]
  simp only [sq]
  rfl

/-- Sum one probe per possible anchor, allowing their data to vary over the grid. -/
theorem power_sum_norm {k r : ℕ} {b : ℝ} (hk : 0 < k) (z : Cell n → Raw n)
    (hm : ∀ x, (∑ a, |z x a|) ≤ b)
    (hs : ∀ x a, z x a ≠ 0 → Cost.Within r x a.1) :
    ‖Finite.embed (∑ x, (power (z x) k).wick (Fock n) 1)‖ ≤
      energyConst r k * Real.sqrt (count n) * Real.sqrt (count n)^k * b^k := by
  refine block_sum_norm hk (fun x => power (z x) k) ?_
    (fun x => power_length (z x) k) (fun x => power_local (z x) (hs x) k)
  intro x
  rw [power_mass_eq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (hm x) k

#print axioms reproduces_word
#print axioms reproduces
#print axioms power_gram
#print axioms power_norm_sq
#print axioms power_sum_norm

end ADM.Split.FlatPair.Coherent
