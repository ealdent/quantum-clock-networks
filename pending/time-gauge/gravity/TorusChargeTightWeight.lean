import TorusChargeTightCriterion

/-! # Controlling omitted translation charge by wavevector moments -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

namespace Charge

/-- Euclidean length of the wavevector, independent of sign and polarization. -/
def wave (a : Site) : ℝ := LatticeTT.freq a.1.val

theorem wave_pos (a : Site) : 0 < wave a :=
  LatticeTT.freq_pos (TensorForm.forward_ne a.1.property)

theorem axis_le_wave (a : Site) (j : I) : |(a.1.val j : ℝ)| ≤ wave a := by
  apply le_of_sq_le_sq _ (wave_pos a).le
  rw [sq_abs,wave,LatticeTT.freq_sq,LatticeTT.freqSq]
  exact Finset.single_le_sum (f:=fun k => (a.1.val k : ℝ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- A frequency ball contains only finitely many polarized sites. -/
theorem finite_ball (R : ℝ) : Set.Finite {a : Site | wave a ≤ R} := by
  obtain ⟨N,hN⟩ := exists_nat_gt R
  let f : Site → (I → ℤ) × Fin 2 := fun a => (a.1.val,a.2)
  have hi : Function.Injective f := by
    intro a b h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (congrArg (fun z : (I → ℤ) × Fin 2 => z.2) h)
  have hb : Set.Finite (Set.univ.pi fun _ : I => Set.Icc (-(N:ℤ)) (N:ℤ)) :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  have hf := (hb.prod (Set.finite_univ : (Set.univ : Set (Fin 2)).Finite)).preimage hi.injOn
  refine hf.subset fun a ha => ⟨?_,mem_univ _⟩
  intro j _
  have ht := abs_le.mp ((axis_le_wave a j).trans (le_trans ha hN.le))
  change -(N:ℤ) ≤ a.1.val j ∧ a.1.val j ≤ (N:ℤ)
  exact_mod_cast ht

def ball (R : ℝ) : Finset Site := (finite_ball R).toFinset

theorem mem_ball {a : Site} {R : ℝ} : a ∈ ball R ↔ wave a ≤ R := by
  simp only [ball,Set.Finite.mem_toFinset,Set.mem_setOf_eq]

/-- Scaled sum over particles. A repeated mode pays its weight each time. -/
def budget (w : AllMode → ℝ) (p : ℝ × AllOcc) : ℝ := p.1 * (p.2.map w).sum

theorem budget_eq (w : AllMode → ℝ) (p : ℝ × AllOcc) :
    budget w p = ∑ i ∈ p.2.toFinset, p.1 * (p.2.count i : ℝ) * w i := by
  simp only [budget,Finset.sum_multiset_map_count,nsmul_eq_mul,Finset.mul_sum,← mul_assoc]

/-- Only wave particles are charged, with weight |k|^(1+δ). -/
def powerWeight (δ : ℝ) : AllMode → ℝ :=
  Sum.elim (fun _ => 0) fun a => wave a.1 ^ (1 + δ)

theorem powerWeight_nonneg (δ : ℝ) (i : AllMode) : 0 ≤ powerWeight δ i := by
  rcases i with g|⟨a,b⟩
  · exact le_rfl
  exact Real.rpow_nonneg (wave_pos a).le _

/-- Sufficient growth, allowing also non-power weights and different weights
for the two signs. -/
def Superlinear (w : AllMode → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ M > 0, ∀ᶠ a in cofinite, ∀ b : Bool, M * wave a ≤ w (.inr (a,b))

theorem power_dominates {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) {a : Site}
    (ha : R ≤ wave a) (b : Bool) :
    R^δ * wave a ≤ powerWeight δ (.inr (a,b)) := by
  change _ ≤ wave a ^ (1 + δ)
  rw [Real.rpow_add (wave_pos a),Real.rpow_one,mul_comm (wave a)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR ha hδ) (wave_pos a).le

theorem superlinear_power {δ : ℝ} (hδ : 0 < δ) : Superlinear (powerWeight δ) := by
  refine ⟨powerWeight_nonneg _,fun M _ => ?_⟩
  have ht : Tendsto wave cofinite atTop := by
    refine tendsto_atTop.mpr fun R => eventually_cofinite.mpr ?_
    exact (finite_ball R).subset fun _ h => (lt_of_not_ge h).le
  filter_upwards [((tendsto_rpow_atTop hδ).comp ht).eventually (eventually_ge_atTop M)]
    with a ha
  intro b
  exact (mul_le_mul_of_nonneg_right ha (wave_pos a).le).trans
    (power_dominates (wave_pos a).le hδ.le le_rfl b)

/-- A deterministic estimate for every occupation, without neutrality. -/
theorem outside_le_budget {w : AllMode → ℝ} {M : ℝ} {S : Finset Site}
    (hw : ∀ i, 0 ≤ w i) (hM : 0 ≤ M)
    (hs : ∀ a ∉ S, ∀ b : Bool, M * wave a ≤ w (.inr (a,b)))
    (j : I) (p : ℝ × AllOcc) (hh : 0 ≤ p.1) :
    M * |outside S j p| ≤ budget w p := by
  have hi (i : AllMode) : M * |omitted S j i| ≤ w i := by
    rcases i with g|⟨a,b⟩
    · simpa only [omitted,Sum.elim_inl,abs_zero,mul_zero] using hw (.inl g)
    by_cases ha : a ∈ S
    · simpa only [omitted,Sum.elim_inr,if_pos ha,abs_zero,mul_zero] using hw (.inr (a,b))
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hM) (hs a ha b)
    cases b <;> simpa [omitted,ha,component] using axis_le_wave a j
  rw [outside,budget,abs_mul,abs_of_nonneg hh,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hh
  generalize p.2 = μ
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons i μ ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hM).trans ?_
    rw [mul_add]
    exact add_le_add (hi i) ih

/-- Explicit radius loss for a superlinear moment on a section containing
the frequency ball. Retaining more modes preserves the estimate. -/
theorem outside_power {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    {S : Finset Site} (hs : ball R ⊆ S) (j : I) (p : ℝ × AllOcc) (hh : 0 ≤ p.1) :
    R^δ * |outside S j p| ≤ budget (powerWeight δ) p := by
  refine outside_le_budget (powerWeight_nonneg _) (Real.rpow_nonneg hR _) ?_ j p hh
  intro a ha
  exact power_dominates hR hδ (lt_of_not_ge fun h => ha (hs (mem_ball.mpr h))).le

#print axioms budget_eq
#print axioms superlinear_power
#print axioms outside_le_budget
#print axioms outside_power

end Charge
end ADM.Quantum.AntiWick.Infinite.Packet
