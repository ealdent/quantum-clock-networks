import TorusChargeCostExpectation

/-! # Null stress rigidity with only a limsup on the mean -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


theorem light_le (v : I → ℝ) (i : Option I) : |light v i| ≤ size v := by
  cases i with
  | none => exact (abs_of_nonneg (size_nonneg _)).le
  | some i =>
    apply le_of_sq_le_sq _ (size_nonneg _)
    rw [sq_abs]
    exact coord_sq v i

theorem block_le (v : I → ℝ) (i j : Option I) : |block v i j| ≤ size v := by
  rw [block,abs_div,abs_mul,abs_of_nonneg (size_nonneg _)]
  rcases (size_nonneg v).eq_or_lt with h|h
  · simp [← h]
  rw [div_le_iff₀ h]
  exact mul_le_mul (light_le v i) (light_le v j) (abs_nonneg _) h.le

theorem tail_le {w : AllMode → ℝ} (hw : ∀ a, |w a| ≤ freq a) (x : Sample)
    (h : 0 < x.2.1) : |tail w x| ≤ budget freq x.2 := by
  rw [budget_eq,tail]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (show omitted x ⊆ x.2.2.toFinset from
      Finset.sdiff_subset) (fun a _ _ => mul_nonneg
        (mul_nonneg h.le (Nat.cast_nonneg _)) (freq_nonneg a))))
  intro a _
  have hn : 0 ≤ intensity x a := mul_nonneg h.le (Nat.cast_nonneg _)
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (hw a) hn

theorem stress4_le (a b : Option I) (x : Sample) (h : 0 < x.2.1) :
    |stress4 x a b| ≤ budget freq x.2 :=
  tail_le (w:=fun i => block (vectorAt i) a b)
    (fun i => (block_le _ _ _).trans_eq (size_component i)) x h

theorem off_le (α : Labels) (δ : ℝ) (x : Sample) (h : 0 < x.2.1) :
    |tail (offWeight α δ) x| ≤ budget freq x.2 := by
  refine tail_le (fun i => ?_) x h
  unfold offWeight
  split
  · exact (abs_of_nonneg (freq_nonneg _)).le
  simpa only [abs_zero] using freq_nonneg i

/-- Occupation convergence, signed expectations and absolute deviations
refer to the same statistic of the same state family. -/
structure Converges (ψ : ℝ → ↥neutral) (f : Sample → ℝ) (c : ℝ) : Prop where
  probability : Tendsto f (escaping ψ) (𝓝 c)
  absolute : ∀ ε > 0, ∀ᶠ y in sections, L1At (fun μ => f (y.1,y.2,μ)) (ψ y.2).val c ε
  finite : ∀ᶠ y in sections, Summable (fun μ => f (y.1,y.2,μ) * ‖(ψ y.2).val μ‖^2)
  mean : Tendsto (expected ψ f) sections (𝓝 c)

theorem converges (hp : Localized α ψ) (hc : Within ψ (minimum α))
    {f : Sample → ℝ} {c : ℝ} (hf : Tendsto f (escaping ψ) (𝓝 c))
    (hb : ∀ x, 0 < x.2.1 → |f x| ≤ budget freq x.2) : Converges ψ f c :=
  ⟨hf,fun _ => dominated_L1 hp hc hf hb,(dominated_mean hp hc hf hb).1,
    (dominated_mean hp hc hf hb).2⟩

/-- Every localized neutral family at minimal limiting mean cost has the
same directed massless tail, even if its occupation support is unbounded. -/
theorem rigidity (hp : Localized α ψ) (hc : Within ψ (minimum α)) :
    (∀ a b : Option I, Converges ψ (fun x => stress4 x a b) (block (-flow α) a b)) ∧
    (∀ δ > 0, Converges ψ (tail (offWeight α δ)) 0) := by
  have ht := cost_limit hp hc
  have ha := (within_necessary hp hc).1
  constructor
  · intro a b
    have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (null_limit hp ha ht) a) b
    exact converges hp hc h (stress4_le a b)
  intro δ hδ
  exact converges hp hc (off_limit hp ha ht hδ) (off_le _ _)

#print axioms stress4_le
#print axioms rigidity

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
