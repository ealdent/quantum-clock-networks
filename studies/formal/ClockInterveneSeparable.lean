import Formal.ClockInterveneNoEntanglement

/-! Bound any finite convex mixture of arbitrary four single-qubit
states. The same physical effects and interventions remain in place. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def TwoSingles (u : Table Pair) := ∃ p q : Table Bool,
  State p ∧ State q ∧ u = tensor p q

def FourSingles (u : Table Box) := ∃ p q : Table Pair,
  TwoSingles p ∧ TwoSingles q ∧ u = tensor p q

def Separable (ρ : Table Box) := ∃ (D : Type) (_ : Fintype D)
    (w : D → ℝ) (v : D → Table Box), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, FourSingles (v i)) ∧ ∀ a b, ρ a b = ∑ i, (w i:ℂ) * v i a b

theorem pair_limit {u : Table Pair} (h : TwoSingles u) : ‖u low high‖ ≤ 1/4 ∧
    ‖u high low‖ ≤ 1/4 := by
  obtain ⟨p,q,s,r,rfl⟩ := h
  have k (i j : Bool) (ne : i ≠ j) : ‖p i j * q i j‖ ≤ 1/4 := by
    rw [norm_mul]
    linarith [mul_le_mul (half_state s ne) (half_state r ne) (norm_nonneg _) (by norm_num)]
  exact ⟨k _ _ (by decide),k _ _ (by decide)⟩

theorem four_limit {u : Table Box} (h : FourSingles u) : ‖signal u low‖ ≤ 1/16 := by
  obtain ⟨p,q,s,r,rfl⟩ := h
  change ‖p low high * q high low‖ ≤ 1/16
  rw [norm_mul]
  linarith [mul_le_mul (pair_limit s).1 (pair_limit r).2 (norm_nonneg _) (by norm_num)]

theorem separable_limit {ρ : Table Box} (s : State ρ) (h : Separable ρ) :
    |gap ρ rate| ≤ 1/8 := by
  obtain ⟨D,inst,w,v,p,n,g,f⟩ := h
  have z : ‖signal ρ low‖ ≤ 1/16 := by
    rw [signal,f]
    refine (norm_sum_le _ _).trans ?_
    have a : (∑ i, w i * (1/16)) = 1/16 := by rw [← sum_mul,n,one_mul]
    rw [← a]
    refine sum_le_sum fun i _ => ?_
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (p _)]
    exact mul_le_mul_of_nonneg_left (four_limit (g i)) (p i)
  rw [main_gap s,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_re_le_norm (signal ρ low)]

theorem conjugate_ok (k : Pair) : State (equator (conj (unitPhase k))) :=
  equator_ok (by rw [starRingEnd_self_apply,mul_comm,unit_norm])

theorem paired_product (k : Pair) : TwoSingles (paired k) :=
  ⟨_,_,equator_ok (unit_norm k),conjugate_ok k,rfl⟩

def shifted (k l : Pair) := tensor (equator (unitPhase k * unitPhase l))
  (equator (conj (unitPhase l)))

theorem shifted_product (k l : Pair) : TwoSingles (shifted k l) := by
  refine ⟨_,_,equator_ok ?_,conjugate_ok l,rfl⟩
  rw [map_mul,mul_mul_mul_comm,unit_norm,unit_norm,one_mul]

def mild := tensor soft soft
def fake := cut whole mild

theorem mild_separable : Separable mild := by
  refine ⟨Pair × Pair,inferInstance,fun _ => 1/16,
    fun i => tensor (paired i.1) (paired i.2),fun _ => by norm_num,?_,
    fun i => ⟨_,_,paired_product _,paired_product _,rfl⟩,?_⟩
  · norm_num [Pair]
  intro a b
  change soft a.1 b.1 * soft a.2 b.2 = _
  rw [soft_mix,soft_mix]
  conv_rhs => rw [Fintype.sum_prod_type]
  change _ = ∑ i, ∑ j, (↑(1/16:ℝ) : ℂ) * (paired i a.1 b.1 * paired j a.2 b.2)
  simp only [← mul_sum,← sum_mul,ofReal_div,ofReal_one,ofReal_ofNat]
  ring

theorem fake_separable : Separable fake := by
  refine ⟨Pair × Pair × Pair,inferInstance,fun _ => 1/64,
    fun i => tensor (shifted i.1 i.2.1) (shifted i.1 i.2.2),fun _ => by norm_num,?_,
    fun i => ⟨_,_,shifted_product _ _,shifted_product _ _,rfl⟩,?_⟩
  · norm_num [Pair]
  intro a b
  rw [show fake a b = _ from local_simulation soft_sparse soft_sparse a b]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  change rotate k soft a.1 b.1 * rotate k soft a.2 b.2 * _ = _
  rw [rotate_soft,rotate_soft]
  conv_rhs => rw [Fintype.sum_prod_type]
  change ((∑ l, shifted k l a.1 b.1) / 4) * ((∑ l, shifted k l a.2 b.2) / 4) * _ =
    ∑ i, ∑ j, (↑(1/64:ℝ) : ℂ) * (shifted k i a.1 b.1 * shifted k j a.2 b.2)
  simp only [← mul_sum,← sum_mul,ofReal_div,ofReal_one,ofReal_ofNat]
  ring

end ClockNetwork.Intervene.PairTest
