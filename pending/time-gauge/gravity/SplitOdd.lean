import SplitOddExact
import SplitEnergyVacuum

/-! # Oddness characterizes universal exactness of translation stencils -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset
open SplitADM
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

private theorem kernel_degree (a : Cell n → ℝ) :
    (kernel a).On (fun l => 2 ≤ l.length) := by
  have h (s : Cell n) (b : Bool) (i j : I) :
      (axisBlock s b i j).On (fun l => 1 ≤ l.length) := by
    unfold axisBlock
    apply Block.On.scale
    apply Block.On.plus <;> apply Block.on_atom <;> simp
  unfold kernel hop
  apply Block.on_collect
  intro x _
  apply Block.On.scale
  apply Block.On.scale
  apply Block.on_collect
  intro s _
  apply Block.on_collect
  intro i _
  apply Block.on_collect
  intro j _
  exact (h s true i j).prod (h (s+x) false i j) (fun l m hl hm => by
    rw [List.length_append]; exact Nat.add_le_add hl hm)

private theorem transport_eq {a : Cell n → ℝ} {Q : Chart n Slot}
    (h : Exact (Fock n) (kernel a) Q) :
    act (transport a) (Q.wick (Fock n)) = (bracket (symp n) (kernel a) Q).wick (Fock n) := by
  rw [transport,act_def,h.result (W.quantum_law n Slot),smul_smul,neg_mul,Complex.I_mul_I,
    neg_neg,one_smul]

/-- Two successive tests against the averaged DeWitt contraction already
force oddness, including for stencils of nonzero mean. -/
theorem odd_of_two_tests (a : Cell n → ℝ)
    (h₁ : Exact (Fock n) (kernel a) (averageFlat n))
    (h₂ : Exact (Fock n) (kernel a) (bracket (symp n) (kernel a) (averageFlat n))) :
    ∀ x, a (-x) = -a x := by
  have hz := W.wick_vacuum _ (W.outer_words (kernel_degree a) (symp n)
    (bracket (symp n) (kernel a) (averageFlat n)))
  have he := kernel_square a
  rw [twice_eq,transport_eq h₁,transport_eq h₂,vact] at he
  have hc : (9/4:ℂ) * (count n:ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (count_pos n).ne')
  have hn : (noise a:ℂ) = 0 := (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hc
  exact (noise_zero a).mp (Complex.ofReal_eq_zero.mp hn)

theorem exact_iff_odd (a : Cell n → ℝ) :
    (∀ Q : Chart n Slot, Exact (Fock n) (kernel a) Q) ↔ ∀ x, a (-x) = -a x :=
  ⟨fun h => odd_of_two_tests a (h _) (h _),odd_exact a⟩

#print axioms odd_exact
#print axioms odd_of_two_tests
#print axioms exact_iff_odd
end ADM.Split.Repeat
