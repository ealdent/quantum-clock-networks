import SignalInfo.Extension.Response

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

variable [NeZero n] {A : RMat (Fin n)} {Dg : ℝ}

theorem TransitiveGraph.cont (g : TransitiveGraph A Dg) : Continuous (response A Dg) := by
  have e : Continuous (fun t : ℝ => exp ℝ (t • A)) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  have r : Continuous (fun t : ℝ => thermal (t • A)) :=
    (e.matrix_trace.inv₀ (fun t => (realExpPD (g.herm t)).trace_pos.ne')).smul e
  exact (r.matrix_mul continuous_const).matrix_trace.div_const Dg

/-- Compare with the constant rank-one state at inverse temperature t.
This avoids a separate statement about the top eigenspace of A. -/
theorem TransitiveGraph.limit (g : TransitiveGraph A Dg) :
    Tendsto (response A Dg) atTop (𝓝 1) := by
  have m : (flatProj n).trace = 1 := uniformSum
  have r : (flatProj n * A).trace = Dg := by
    rw [trace_mul_comm]
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,flatProj,of_apply,← Finset.sum_mul,
      g.degree,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have z := (cardPos (n := n)).ne'
    field_simp
  apply tendsto_order.mpr
  constructor
  · intro a l
    have p := mul_pos (sub_pos.mpr l) g.pos
    filter_upwards [eventually_gt_atTop ((Real.log n - seriesEntropy (flatProj n)) /
      ((1-a)*Dg)),eventually_gt_atTop 0] with t k h
    have e := realVar flatPSD m (g.herm t)
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,r] at e
    have b := realVar (thermalPD (g.herm t)).posSemidef (thermalMass (g.herm t))
      (show (0 : RMat (Fin n)).IsHermitian by simp [IsHermitian])
    rw [Matrix.mul_zero,trace_zero,add_zero,exp_zero,trace_one,Fintype.card_fin] at b
    have q := scaledValue g t
    unfold logZr at q
    apply lt_of_mul_lt_mul_left _ (mul_pos h g.pos).le
    linarith only [q,b,e,(div_lt_iff₀ p).mp k]
  exact fun _ l => Eventually.of_forall fun t => (g.bound t).trans_lt l

theorem TransitiveGraph.parameter (g : TransitiveGraph A Dg) {b : ℝ} (p : 0 < b) (l : b < 1) :
    ∃! t : ℝ, 0 < t ∧ response A Dg t = b := by
  obtain ⟨s,h,u⟩ := ((g.limit.eventually (lt_mem_nhds l)).and (eventually_gt_atTop 0)).exists
  obtain ⟨t,_,e⟩ := intermediate_value_Icc u.le g.cont.continuousOn
    (show b ∈ Set.Icc (response A Dg 0) (response A Dg s) from
      ⟨g.atZero.trans_le p.le,le_of_lt h⟩)
  exact ⟨t,⟨g.increasing.lt_iff_lt.mp (by rw [g.atZero,e]; exact p),e⟩,
    fun _ k => g.increasing.injective (k.2.trans e.symm)⟩

/-- Proposition 2(b). Connectivity is unnecessary for a regular transitive graph. -/
theorem transitiveOptimum (g : TransitiveGraph A Dg) {t : ℝ} (p : 0 < t) :
    let c := fun i j => response A Dg t * A i j
    let G := thermal (t • A)
    G ∈ Feasible (uniform n) c ∧
      (∀ B ∈ Feasible (uniform n) c, seriesEntropy B ≤ seriesEntropy G) ∧
      seriesEntropy G = logZr (t • A) - t * Dg * response A Dg t := by
  intro c G
  have nn : Off (t • A) := by
    intro i j _
    rcases g.simple i j with h|h <;> simp [h,p.le]
  have v (i j : Fin n) (h : A i j = 1) :
      G i j = Real.sqrt (uniform n i*uniform n j)*c i j := by
    unfold G c
    rw [g.edge t i j h,uniform,uniform,Real.sqrt_mul_self (by positivity),h]
    ring
  have a : G ∈ Feasible (uniform n) c := by
    refine ⟨(thermalPD (g.herm t)).posSemidef,g.vertex t,?_⟩
    intro i j _
    rcases g.simple i j with h|h
    · simpa [c,h,G] using heatNonneg (g.herm t) nn i j
    exact (v i j h).ge
  have e (i j) (l : i ≠ j) : matLog a.1.isHermitian i j = t * A i j := by
    rw [thermalLog (g.herm t)]
    simp [centered,l]
  refine ⟨a,certify uniformPos uniformSum a (thermalPD (g.herm t)) ?_ ?_,?_⟩
  · intro i j l; rw [e i j l]; exact nn i j l
  · intro i j l
    rw [e i j l]
    rcases g.simple i j with h|h
    · rw [h,mul_zero,zero_mul]
    rw [v i j h,sub_self,mul_zero]
  unfold G
  linarith only [scaledValue g t]

end SignalRead.Extension
