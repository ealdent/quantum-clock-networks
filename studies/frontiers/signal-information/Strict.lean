import Frontiers.signal_information.extensions.Dual

/-! A weak increase in all pairwise overlaps can be made strict with
arbitrarily little loss of information, when no threshold equals one.
The perturbation takes place in the Gram matrix, at fixed priors. -/
namespace SignalLab
open SignalInfo Matrix Finset Filter Topology
open scoped ComplexOrder
noncomputable section

variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ} {G : RMat (Fin n)}

def parallel (p : Fin n → ℝ) : RMat (Fin n) :=
  Matrix.of fun i j => Real.sqrt (p i * p j)

theorem parallel_pos (hp : ∀ i, 0 < p i) : (parallel p).PosSemidef := by
  let M : Matrix Unit (Fin n) ℝ := Matrix.of fun _ i => Real.sqrt (p i)
  have e : parallel p = Mᴴ * M := by
    ext i j
    simp [parallel,M,Matrix.mul_apply,Real.sqrt_mul (hp i).le]
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

theorem parallel_sat (hp : ∀ i, 0 < p i) (lt : ∀ i j, i ≠ j → c i j ≤ 1) :
    parallel p ∈ Feasible p c := by
  refine ⟨parallel_pos hp,fun i => Real.sqrt_mul_self (hp i).le,?_⟩
  intro i j h
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (lt i j h)

theorem realize_bound (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (h : G ∈ Feasible p c) :
    ∃ x : Vectors n n, Units x ∧ gram p x = toComplex G ∧ info hp x = seriesEntropy G ∧
      ∀ i j, i ≠ j → c i j ≤ ‖overlap x i j‖ := by
  obtain ⟨x,u,g,s⟩ := realize hp h.1 h.2.1
  refine ⟨x,u,g,s.trans (seriesEntropy_eq_vNEntropy h.1 (tr_one sp h)).symm,?_⟩
  intro i j ne
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j)))
  rw [← gram_norm hp,g,toComplex,Matrix.map_apply,Complex.norm_real,Real.norm_eq_abs]
  exact (h.2.2 i j ne).trans (le_abs_self _)

def toward (p : Fin n → ℝ) (G : RMat (Fin n)) (t : ℝ) :=
  (1-t) • G + t • parallel p

theorem closer_matrix (hp : ∀ i, 0 < p i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (h : G ∈ Feasible p c) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    toward p G t ∈ Feasible p c ∧
      ∀ i j, i ≠ j → Real.sqrt (p i * p j)*c i j < toward p G t i j := by
  have f (i j : Fin n) (ne : i ≠ j) :
      Real.sqrt (p i * p j)*c i j < toward p G t i j := by
    have s := Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))
    have q := mul_lt_of_lt_one_right s (lt i j ne)
    simp only [toward,Matrix.add_apply,Matrix.smul_apply,parallel,of_apply,smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left q ht.1,
      mul_le_mul_of_nonneg_left (h.2.2 i j ne) (sub_nonneg.mpr ht.2.le)]
  refine ⟨⟨(h.1.smul (sub_nonneg.mpr ht.2.le)).add ((parallel_pos hp).smul ht.1.le),
    ?_,fun i j ne => (f i j ne).le⟩, f⟩
  intro i
  simp only [toward,Matrix.add_apply,Matrix.smul_apply,h.2.1,parallel,of_apply,
    Real.sqrt_mul_self (hp i).le,smul_eq_mul]
  ring

theorem strict_replacement (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (lt : ∀ i j, i ≠ j → c i j < 1) (h : G ∈ Feasible p c) {s : ℝ}
    (low : s < seriesEntropy G) :
    ∃ x : Vectors n n, Units x ∧ (∀ i j, i ≠ j → c i j < ‖overlap x i j‖) ∧
      s < info hp x := by
  have e : toward p G 0 = G := by simp [toward]
  have ct : Continuous (toward p G) := by unfold toward; fun_prop
  have near : Tendsto (toward p G) (𝓝[>] (0:ℝ)) (𝓝[Feasible p c] G) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa only [e] using (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))),
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).mono fun _ t =>
        (closer_matrix hp lt h t).1⟩
  have tail := (seriesEntropy_continuousOn sp G h).tendsto.comp near
  obtain ⟨t,ht,b⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    (tail.eventually (Ioi_mem_nhds low))).exists
  obtain ⟨w,r⟩ := closer_matrix hp lt h ht
  obtain ⟨x,u,g,z,_⟩ := realize_bound hp sp w
  refine ⟨x,u,?_,z.symm ▸ b⟩
  intro i j ne
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg (p i*p j))
  rw [← gram_norm hp,g,toComplex,Matrix.map_apply,Complex.norm_real,Real.norm_eq_abs]
  exact (r i j ne).trans_le (le_abs_self _)

end
end SignalLab
