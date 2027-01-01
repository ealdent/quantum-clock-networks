import MomentTerm

/-! # Specialization at a complex exponent for the whole algebraic tower -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130


/-- A single value works for every admissible interval, approximant and
polynomial weight. The latter specializes by evaluation at the exponent.
Only the given configuration has to read the base label positively. -/
theorem tower_polynomial {Y : L} {p : ℕ → Wave} (hp : p ∈ Order.tower Y)
    (α : ℂ) (z : Q) (pos : ∀ x, 0 < eval x (region.read z Y)) :
    ∃ l : ℂ, ∀ {a b : ℝ}, 0 < a → (∀ x, eval x (region.read z Y) ∈ Set.Icc a b) →
      ∀ (g : ℂ[X]) (F : ℕ → ℕ →₀ ℂ), Approximates α a b F →
        Tendsto (fun n => (F n).sum (fun j c => c * (g.eval (j:ℂ) * (p j).val z)))
          atTop (𝓝 (g.eval α * l)) := by
  refine Order.tower_induction hp (P := fun p =>
    ∃ l : ℂ, ∀ {a b : ℝ}, 0 < a → (∀ x, eval x (region.read z Y) ∈ Set.Icc a b) →
      ∀ (g : ℂ[X]) (F : ℕ → ℕ →₀ ℂ), Approximates α a b F →
        Tendsto (fun n => (F n).sum (fun j c => c * (g.eval (j:ℂ) * (p j).val z)))
          atTop (𝓝 (g.eval α * l))) ?_ ?_ ?_ ?_
  · intro k f A w hf
    refine ⟨f.eval α * mean (asComplex (region.read z A) *
      exponent (α-(k:ℂ)) (region.read z Y) pos) * w.val z, ?_⟩
    intro a b ha hy g F hF
    have e := term_limit α z ha hy k (g*f) A w
      (fun j hj => by rw [Polynomial.eval_mul,hf _ hj,mul_zero]) F hF
    simpa only [Polynomial.eval_mul,w_smul,mul_assoc] using e
  · refine ⟨0, ?_⟩
    intro a b ha hy g F hF
    simp only [Pi.zero_apply,w_zero,mul_zero,Finsupp.sum,Finset.sum_const_zero]
    exact tendsto_const_nhds
  · intro p q ih ik
    obtain ⟨l,h⟩ := ih
    obtain ⟨d,k⟩ := ik
    refine ⟨l+d,?_⟩
    intro a b ha hy g F e
    simp only [Pi.add_apply,w_add,mul_add,Finsupp.sum_add]
    exact (h ha hy g F e).add (k ha hy g F e)
  · intro c p ih
    obtain ⟨l,h⟩ := ih
    refine ⟨c*l,?_⟩
    intro a b ha hy g F e
    rw [show g.eval α * (c*l) = c*(g.eval α*l) by ring]
    refine ((h ha hy g F e).const_mul c).congr' (Eventually.of_forall fun n => ?_)
    rw [Finsupp.mul_sum]
    apply Finsupp.sum_congr
    intro j _
    simp only [Pi.smul_apply,w_smul]
    ring

theorem tower_limit {Y : L} {p : ℕ → Wave} (hp : p ∈ Order.tower Y)
    (α : ℂ) (z : Q) {a b : ℝ} (ha : 0 < a)
    (hy : ∀ x, eval x (region.read z Y) ∈ Set.Icc a b) :
    ∃ l : ℂ, ∀ F, Approximates α a b F →
      Tendsto (fun n => (F n).sum (fun j c => c * (p j).val z)) atTop (𝓝 l) := by
  obtain ⟨l,e⟩ := tower_polynomial hp α z (fun x => ha.trans_le (hy x).1)
  refine ⟨l,fun F h => ?_⟩
  simpa only [Polynomial.eval_one,one_mul] using e ha hy 1 F h

/-- The specialization annihilates the ideal of indices shifted by α. -/
theorem tower_shift {Y : L} {p : ℕ → Wave} (hp : p ∈ Order.tower Y)
    (α : ℂ) (z : Q) {a b : ℝ} (ha : 0 < a)
    (hy : ∀ x, eval x (region.read z Y) ∈ Set.Icc a b)
    (F : ℕ → ℕ →₀ ℂ) (hF : Approximates α a b F) :
    Tendsto (fun n => (F n).sum (fun j c => c * ((((j:ℂ)-α) • p j : Wave).val z)))
      atTop (𝓝 0) := by
  obtain ⟨_,e⟩ := tower_polynomial hp α z (fun x => ha.trans_le (hy x).1)
  have h := e ha hy (Polynomial.X - Polynomial.C α) F hF
  have hg (x : ℂ) : (Polynomial.X - Polynomial.C α).eval x = x-α := by
    rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [hg,sub_self,zero_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  apply Finsupp.sum_congr
  intro j _
  rw [hg,w_smul]

#print axioms tower_polynomial
#print axioms tower_limit
#print axioms tower_shift
end ADM.Quantum.Response.Mellin
