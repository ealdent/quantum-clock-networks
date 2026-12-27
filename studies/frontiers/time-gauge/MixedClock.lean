import Frontiers.time_gauge.extensions.Independent

/-! A mixed clock fit permits singular states, arbitrary size-dependent time
and a vanishing error. Conservation alone makes its predictions converge. -/
namespace SizeTest
open Complex Matrix Filter Topology SizeRead
open scoped ComplexOrder
noncomputable section

def phaseGate (t : ℝ) : LocalState := Matrix.diagonal fun i => rotor (linearPhase t i)
def evolve (t : ℝ) (D : LocalState) := phaseGate t * D * (phaseGate t)ᴴ

theorem gate_unit (t : ℝ) : (phaseGate t)ᴴ * phaseGate t = 1 := by
  rw [phaseGate,diagonal_conjTranspose,diagonal_mul_diagonal]
  have h (r : ℝ) : star (rotor r) * rotor r = 1 := by
    rw [← rotor_neg,mul_comm,rotor_cancel]
  simp only [Pi.star_apply,h]
  rfl

theorem evolve_density {D : LocalState} (h : density D) (t : ℝ) : density (evolve t D) := by
  refine ⟨h.1.mul_mul_conjTranspose_same _,?_⟩
  rw [evolve,trace_mul_cycle,gate_unit,Matrix.one_mul,h.2]

theorem evolve_entry (D : LocalState) (t : ℝ) (i j : Fin 3) :
    evolve t D i j = rotor (linearPhase t i - linearPhase t j) * D i j := by
  rw [evolve,phaseGate,diagonal_conjTranspose,mul_diagonal,diagonal_mul,Pi.star_apply,
    sub_eq_add_neg,rotor_add,rotor_neg]
  ring

theorem total (D : LocalState) (t : ℝ) (i j : Pair) (e : sector i = sector j) :
    iid (evolve t D) i j = iid D i j := by
  have z : linearPhase t i.1 - linearPhase t j.1 +
      (linearPhase t i.2 - linearPhase t j.2) = 0 := by
    have m : (i.1.val:ℝ) + i.2.val = (j.1.val:ℝ) + j.2.val := by
      exact_mod_cast (show i.1.val + i.2.val = j.1.val + j.2.val from e)
    unfold linearPhase
    linear_combination t*m
  rw [iid,iid,kroneckerMap_apply,kroneckerMap_apply,evolve_entry,evolve_entry,mul_mul_mul_comm,
    ← rotor_add,z,rotor,ofReal_zero,mul_zero,exp_zero,one_mul]

theorem conserved {E : Test} (h : Allowed E) (D : LocalState) (t : ℝ) :
    expect E (iid (evolve t D)) = expect E (iid D) := by
  simp only [expect,trace,diag_apply,Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases z : sector i = sector j
  · rw [total D t i j z]
  rw [h.conserve _ _ (Ne.symm z),mul_zero,mul_zero]

def mixedFit (ρ : ℝ → LocalState) :=
  ∃ (T : ℝ → ℝ) (D : LocalState), density D ∧
    ∀ i j, Tendsto (fun s => evolve (T s) (ρ s) i j) atTop (𝓝 (D i j))

theorem predicts_iid {ρ : ℝ → LocalState} (fit : mixedFit ρ) (E : Test) (h : Allowed E) :
    ∃ d, Tendsto (fun s => expect E (iid (ρ s))) atTop (𝓝 d) := by
  obtain ⟨T,D,_,l⟩ := fit
  refine ⟨expect E (iid D),?_⟩
  have eq (s : ℝ) := conserved h (ρ s) (T s)
  simp_rw [← eq]
  simp only [expect,trace,diag_apply,Matrix.mul_apply,iid,kroneckerMap_apply]
  exact (continuous_re.tendsto _).comp
    (tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      ((l _ _).mul (l _ _)).mul_const _)

theorem independent {ρ : ℝ → LocalState} {f : ℝ → Triple} {b : Triple}
    (o : Winding f b) (valid : ∀ᶠ s in atTop, density (ρ s)) (fit : mixedFit ρ) :
    ∃ p, ∀ δ, late (fun s => prob (witness p) (f s))
      (fun s => expect (witness p) (iid (ρ s))) δ → best b + loss b ≤ δ :=
  extra o valid fun p => predicts_iid fit _ (all_full p).1

end
end SizeTest
