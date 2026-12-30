import TorusPacketPoisson

/-! # The actual coherent packet, projected to exact translation charge zero -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}

abbrev Labels := AllMode → ℂ

/-- All squared moduli are rational with a common denominator. The integer
occupation giving their numerators has zero total character. -/
def Admissible (z : Mode S → ℂ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ μ : Occ S, TorusQuantum.momentum μ = 0 ∧
    ∀ i, ‖z i‖^2 = (μ.count i : ℝ) / q

def center (z : Mode S → ℂ) (h : ℝ) := (Real.sqrt h)⁻¹ • z

def source (z : Mode S → ℂ) (h : ℝ) := Ray.insert S (coherent (center z h))

def state (z : Mode S → ℂ) (h : ℝ) : ↥neutral := Ray.prepared (source z h)

theorem source_unit (z : Mode S → ℂ) (h : ℝ) : ‖source z h‖ = 1 := by
  rw [source,LinearIsometry.norm_map,coherent_norm]

theorem neutral_copies {μ : Occ S} (hμ : TorusQuantum.momentum μ = 0) (n : ℕ) :
    TorusQuantum.momentum (n • μ) = 0 := by
  funext j
  rw [TorusQuantum.momentum,Multiset.map_nsmul,Multiset.sum_nsmul]
  change n • TorusQuantum.momentum μ j = 0
  rw [hμ,Pi.zero_apply,smul_zero]

variable {z : Mode S → ℂ} {q : ℕ} {μ : Occ S}

theorem weight_bound (hq : 0 < q) (hm : ∀ i, ‖z i‖^2 = (μ.count i : ℝ) / q)
    {h : ℝ} (hh : 0 < h) :
    1 ≤ price μ * Ray.penalty S (rounds q h) *
      ‖coherent (center z h) (rounds q h • μ)‖^2 := by
  let n := rounds q h
  let x : Mode S → ℝ := fun i => ‖center z h i‖^2
  have he (i : Mode S) : x i = (h⁻¹/(q:ℝ)) * μ.count i := by
    dsimp only [x,center]
    rw [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
      Real.sq_sqrt hh.le,hm]
    ring
  have hp (i : Mode S) :
      1 ≤ premium (μ.count i) * (4 * ((n:ℝ)+1)) *
        (Real.exp (-x i) * (x i ^ (n*μ.count i) / ((n*μ.count i).factorial:ℝ))) := by
    apply poisson
    · rw [he]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    · rw [he]
      exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)
  have hprod := Finset.prod_le_prod (s:=Finset.univ)
    (fun (_ : Mode S) _ => zero_le_one) (fun i _ => hp i)
  simp only [Finset.prod_const_one,Finset.prod_mul_distrib,← Real.exp_sum,
    Finset.prod_const,Finset.card_univ,Finset.sum_neg_distrib] at hprod
  rw [coherent_apply,phi_squared]
  simp only [Multiset.count_nsmul]
  rw [Ray.penalty,mul_pow]
  exact hprod

theorem mass (hq : 0 < q) (hμ : TorusQuantum.momentum μ = 0)
    (hm : ∀ i, ‖z i‖^2 = (μ.count i : ℝ) / q) {h : ℝ} (hh : 0 < h) :
    1 ≤ price μ * Ray.penalty S (rounds q h) * ‖Ray.onto (source z h)‖^2 := by
  have hn := Ray.entry_le (coherent (center z h)) _ (neutral_copies hμ (rounds q h))
  exact (weight_bound hq hm hh).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn _) (mul_nonneg (price_pos _).le (Ray.penalty_nonneg _ _)))

theorem state_unit (hz : Admissible z) {h : ℝ} (hh : 0 < h) : ‖state z h‖ = 1 := by
  obtain ⟨q,hq,μ,hμ,hm⟩ := hz
  exact Ray.prepared_unit _ (mass hq hμ hm hh)

#print axioms neutral_copies
#print axioms weight_bound
#print axioms mass
#print axioms state_unit

end ADM.Quantum.AntiWick.Infinite.Packet
