import ShapeTowerBase

/-! # Elementary stability of the polynomial sequence space -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

variable {Y : L} {p : ℕ → Wave}

/-- It suffices to check a fixed linear operator on shifted powers. -/
theorem tower_op (A : Op) (hp : p ∈ tower Y)
    (h : ∀ (k : ℕ) (f : Polynomial ℂ) (a : L) (w : Wave),
      (∀ j : ℕ, j < k → f.eval (j:ℂ) = 0) →
      (fun j : ℕ => f.eval (j:ℂ) • A (mult (a * Y^(j-k)) w)) ∈ tower Y) :
    (fun j => A (p j)) ∈ tower Y := by
  refine tower_induction hp (P := fun q => (fun j => A (q j)) ∈ tower Y) ?_ ?_ ?_ ?_
  · intro k f a w hf
    simp only [map_smul]
    exact h k f a w hf
  · simpa only [Pi.zero_apply,map_zero] using (tower Y).zero_mem
  · intro q r hq hr
    simp only [Pi.add_apply,map_add]
    exact (tower Y).add_mem hq hr
  · intro c q hq
    simp only [Pi.smul_apply,map_smul]
    exact (tower Y).smul_mem c hq

theorem tower_mult (b : L) (hp : p ∈ tower Y) :
    (fun j => mult b (p j)) ∈ tower Y := by
  refine tower_op (mult b) hp ?_
  intro k f a w hf
  have e (x : L) : mult b (mult x w) = mult x (mult b w) :=
    LinearMap.congr_fun (mult_comm b x) w
  simp only [e]
  exact tower_term Y k f a (mult b w) hf

theorem tower_polynomial (f : Polynomial ℂ) (hp : p ∈ tower Y) :
    (fun j : ℕ => f.eval (j:ℂ) • p j) ∈ tower Y := by
  refine tower_induction hp
    (P := fun q => (fun j : ℕ => f.eval (j:ℂ) • q j) ∈ tower Y) ?_ ?_ ?_ ?_
  · intro k g a w hg
    simp only [smul_smul,← Polynomial.eval_mul]
    exact tower_term Y k (f*g) a w (fun j hj => by rw [Polynomial.eval_mul,hg j hj,mul_zero])
  · simpa only [Pi.zero_apply,smul_zero] using (tower Y).zero_mem
  · intro q r hq hr
    simp only [Pi.add_apply,smul_add]
    exact (tower Y).add_mem hq hr
  · intro c q hq
    simp only [Pi.smul_apply,smul_comm _ c]
    exact (tower Y).smul_mem c hq

theorem tower_index (hp : p ∈ tower Y) :
    (fun j : ℕ => (j:ℂ) • p j) ∈ tower Y := by
  simpa only [Polynomial.eval_X] using tower_polynomial Polynomial.X hp

#print axioms tower_op
#print axioms tower_mult
#print axioms tower_polynomial
#print axioms tower_index

end ADM.Quantum.Response.Order
