import KernelTrace

/-! # Exact null directions and stability under simultaneous point splitting -/
noncomputable section
namespace ADM.Quantum.KernelTrace
open TorusSpace TorusSpace.KernelTrace Wheeler Filter
open scoped Topology
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 190000

private theorem entry_nonneg (z : Q) (p : Poly L) (i j : J) : 0 ≤ avg (rowMass p i j z) :=
  mean_nonneg _ (fun x => by rw [rowMass_eval]; exact mass_nonneg _)

private theorem entry_le (z : Q) (p : Poly L) (i j : J) :
    avg (rowMass p i j z) ≤ size z p := by
  have a : avg (rowMass p i j z) ≤ ∑ k : J, avg (rowMass p i k z) :=
    Finset.single_le_sum (fun k _ => entry_nonneg z p i k) (Finset.mem_univ j)
  exact a.trans (Finset.single_le_sum
    (fun k _ => Finset.sum_nonneg (fun m _ => entry_nonneg z p k m)) (Finset.mem_univ i))

private theorem size_zero (z : Q) (p : Poly L) :
    size z p = 0 ↔ ∀ i j : J, ∀ a : Point × Point, region.entry z p i j a = 0 := by
  constructor
  · intro h i j a
    have hm : mass (region.mixedRow z p a.1 i j) = 0 := by
      by_contra he
      have hp := lt_of_le_of_ne (mass_nonneg _) (Ne.symm he)
      have ha := avg_pos_of_point (rowMass p i j z)
        (fun x => by rw [rowMass_eval]; exact mass_nonneg _) a.1
        (by rw [rowMass_eval]; exact hp)
      exact ha.not_ge ((entry_le z p i j).trans h.le)
    have e := point_bound (region.mixedRow z p a.1 i j) a.2
    rw [hm,mul_zero] at e
    exact sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))
  · intro h
    have he (i j : J) : rowMass p i j z = 0 := by
      apply eval_ext
      intro x
      have er : region.mixedRow z p x i j = 0 :=
        eval_ext (fun y => by rw [map_zero]; exact h i j (x,y))
      rw [rowMass_eval,er,map_zero]
      simp [mass]
    simp only [size,he,map_zero,Finset.sum_const_zero]

private theorem join_zero (r s : ℝ) : KernelControl.join r s = 0 ↔ r = 0 ∧ s = 0 := by
  rw [Complex.ext_iff,KernelControl.re_join,KernelControl.im_join,Complex.zero_re,Complex.zero_im]

/-- The seminorm sees exactly the wave value and the regular kernel at
this configuration. It can have a null space in the full wave domain. -/
theorem energy_zero (z : Q) (p : Wave) :
    energy z p = 0 ↔ p.val z = 0 ∧
      ∀ i j : J, ∀ a : Point × Point, KernelControl.regular z p i j a = 0 := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  simp only [energy_eval,realEnergy,KernelControl.regular_wave,KernelControl.wave_apply,join_zero]
  constructor
  · intro h
    have va := sq_nonneg (region.calculus.val z a)
    have vb := sq_nonneg (region.calculus.val z b)
    have sa := size_nonneg z a
    have sb := size_nonneg z b
    have ea := (size_zero z a).mp (by linarith)
    have eb := (size_zero z b).mp (by linarith)
    exact ⟨⟨sq_eq_zero_iff.mp (by linarith),sq_eq_zero_iff.mp (by linarith)⟩,
      fun i j x => ⟨ea i j x,eb i j x⟩⟩
  · rintro ⟨⟨va,vb⟩,h⟩
    have ea := (size_zero z a).mpr (fun i j x => (h i j x).1)
    have eb := (size_zero z b).mpr (fun i j x => (h i j x).2)
    simp only [va,vb,ea,eb,zero_pow (by decide : 2 ≠ 0),add_zero]

/-- A moving split requires no rate condition even for energy convergence.
The same input estimate works simultaneously for every separation. -/
theorem split_uniform (u : Interaction) (Λ : ℝ) (N : R) (z : Q)
    {F : ℕ → Wave} {p : Wave}
    (h : Tendsto (fun n => energy z (F n - p)) atTop (𝓝 0)) :
    TendstoUniformly (fun n d => splitNormal N z u Λ d (F n))
      (fun d => splitNormal N z u Λ d p) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have e := h.const_mul (weight u Λ N z)
  rw [mul_zero] at e
  filter_upwards [e.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
  intro d
  rw [dist_comm,dist_eq_norm,← map_sub]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((split_bound u Λ N z d (F n-p)).trans_lt hn)

theorem split_limit_energy (u : Interaction) (Λ : ℝ) (N : R) (z : Q)
    {F : ℕ → Wave} {p : Wave} {d : ℕ → Point}
    (h : Tendsto (fun n => energy z (F n - p)) atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => splitNormal N z u Λ (d n) (F n)) atTop (𝓝 ((H u Λ N p).val z)) := by
  have hc : Continuous (fun y => splitNormal N z u Λ y p) := by
    obtain ⟨a,b,rfl⟩ := Domain.cases _ p
    simp only [splitNormal, Region.splitOperator_wave]
    exact (Complex.continuous_ofReal.comp (region.continuous_splitH z _ _ a)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (region.continuous_splitH z _ _ b)))
  rw [← KernelControl.split_zero]
  have hh := hc.continuousAt.tendsto.comp hd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (split_uniform u Λ N z h) (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp hh (ε/2) (half_pos hε)] with n ha hb
  exact (dist_triangle _ (splitNormal N z u Λ (d n) p) _).trans_lt
    ((add_lt_add (by rw [dist_comm]; exact ha (d n)) hb).trans_eq (add_halves ε))

#print axioms energy_zero
#print axioms split_uniform
#print axioms split_limit_energy
end ADM.Quantum.KernelTrace
