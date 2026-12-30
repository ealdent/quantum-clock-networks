import TorusOrbitEnergyJet

/-! # Uniform coercivity and chart control by the de Sitter energy -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a}
  {d y z : ChartState} {x p : Slots} {L M : Differential} {i : Site} {b : Band}

def timeBudget (s a : ℝ) := 1 + inertia (s-a) + (inertia (s+a))⁻¹

theorem timeBudget_one (s a : ℝ) : 1 ≤ timeBudget s a :=
  (le_add_of_nonneg_right (inertia_pos _).le).trans
    (le_add_of_nonneg_right (inv_nonneg.mpr (inertia_pos _).le))

theorem timeBudget_pos (s a : ℝ) : 0 < timeBudget s a :=
  zero_lt_one.trans_le (timeBudget_one s a)

theorem inertia_bounds (hd : d ∈ domain s a) :
    inertia d.1 ≤ timeBudget s a ∧ (inertia d.1)⁻¹ ≤ timeBudget s a := by
  obtain ⟨hm,hp⟩ := abs_le.mp (domain_iff.mp hd).1
  have h₁ : inertia d.1 ≤ inertia (s-a) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have h₂ : inertia (s+a) ≤ inertia d.1 :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  unfold timeBudget
  constructor
  · linarith only [h₁,inv_nonneg.mpr (inertia_pos (s+a)).le]
  · rw [← one_div]
    refine (one_div_le_one_div_of_le (inertia_pos _) h₂).trans ?_
    rw [one_div]
    exact le_add_of_nonneg_left (add_nonneg zero_le_one (inertia_pos _).le)

theorem comoving_bound (hd : d ∈ domain s a) :
    comovingSq d ≤ timeBudget s a * vacuumEnergy (weaken d) := by
  rw [comovingSq,vacuumEnergy_eval,mul_add,mul_add,← mul_assoc (timeBudget s a) (inertia d.1)]
  have h₁ : 1 ≤ timeBudget s a * inertia d.1 := by
    rw [← div_le_iff₀ (inertia_pos _),one_div]
    exact (inertia_bounds hd).2
  exact add_le_add ((le_mul_of_one_le_left (physicalMass_pos _) (timeBudget_one s a)).trans
    (le_add_of_nonneg_right (mul_nonneg (timeBudget_pos _ _).le (stiffness_pos _))))
    (le_mul_of_one_le_left (physicalMass_pos _) h₁)

theorem comoving_sum (x : Coord) :
    Summable (fun i => coefficient x.2 i ^ 2) := by
  simp only [sq]
  exact (LatticeAtlas.mode_sum _ _).summable

theorem shear_mass (x : Coord) (g : Fin 5) : x.1 g ^ 2 ≤ physicalMass (weakCoord x) := by
  rw [physicalMass_apply]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (x.1 j)) (Finset.mem_univ g)).trans
    (le_add_of_nonneg_right (tsum_nonneg fun _ => sq_nonneg _))

theorem wave_mass (x : Coord) (i : Index) :
    coefficient x.2 i ^ 2 ≤ physicalMass (weakCoord x) := by
  rw [physicalMass_apply]
  exact ((comoving_sum x).le_tsum i (fun _ _ => sq_nonneg _)).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem band_mass (x : Coord) (b : Band) (k : Fin 2) :
    bandRead x b k ^ 2 ≤ physicalMass (weakCoord x) := by
  cases b with
  | inl g =>
    by_cases h : k = 0
    · simpa [bandRead,h] using shear_mass x g
    simpa [bandRead,h] using physicalMass_pos x
  | inr i => exact wave_mass _ _

def controlSlots (B : ℝ) : Slots :=
  (fun _ => B,fun i k => B / envelope (idx i k)^2)

theorem slot_bound {q : Coord} (h : physicalMass (weakCoord q) ≤ B * C) :
    SlotError (controlSlots B) (slots q - slots 0) C := by
  constructor
  · intro j
    simpa [controlSlots,slots] using (shear_mass q j).trans h
  intro i k
  have ht := (wave_mass q (idx i k)).trans h
  simp only [coefficient,mul_pow] at ht
  change (q.2 (idx i k) - 0)^2 ≤ (B / envelope (idx i k)^2) * C
  rw [sub_zero,div_mul_eq_mul_div,le_div_iff₀' (pow_pos (envelope_pos _) _)]
  exact ht

theorem vacuum_path (w : Window u a) (ht : 0 ≤ T) (ht' : T ≤ a) :
    StrongPath T w vacuumEnergy (fun _ => 0) (fun _ => 0) := by
  have hz : ‖(0 : Coord)‖ ≤ a/4 := by rw [norm_zero]; exact div_nonneg w.pos.le (by norm_num)
  refine ⟨ht,ht',fun _ _ => hz,fun _ _ => hz,continuousOn_const,continuousOn_const,
    vacuumEnergy_zero s,fun _ _ _ _ _ => vacuumEnergy_pos _,controlSlots (timeBudget s a),
    controlSlots (timeBudget s a),?_⟩
  intro t _ q m hd
  have h := comoving_bound hd
  exact ⟨slot_bound ((le_add_of_nonneg_right (physicalMass_pos m)).trans h),
    slot_bound ((le_add_of_nonneg_left (physicalMass_pos q)).trans h)⟩

#print axioms comoving_bound
#print axioms vacuum_path
end ADM.Quantum.Osgood
