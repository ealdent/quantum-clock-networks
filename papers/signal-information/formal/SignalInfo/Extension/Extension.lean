import SignalInfo.Extension.Limit

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable [NeZero n] {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}

omit [NeZero n] in
theorem enlarge (hp : ∀ i, 0 < p i) (R : Ensemble n (Fin n)) (d : n ≤ Fintype.card E) :
    ∃ S : Ensemble n E, S.chi hp = R.chi hp ∧ fidelities S = fidelities R := by
  obtain ⟨f⟩ : Nonempty (Fin n ↪ E) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin])
  obtain ⟨J,j⟩ := inclusionOf f f.injective
  have tr (i : Fin n) : (J * R.state i * Jᴴ).trace = 1 := by
    rw [trace_mul_comm,← Matrix.mul_assoc,j,Matrix.one_mul,R.tr]
  let S : Ensemble n E := ⟨_,fun i => (R.ps i).mul_mul_conjTranspose_same J,tr⟩
  exact ⟨S,preserve (S := S) (R := R) j (fun _ => rfl) hp⟩

theorem embeddedValue (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Ensemble n (Fin n)) :
    holevo (extend R) hp = R.chi hp := by
  have h := (exactEmbedding R hp).1
  rw [informationEq hp sp] at h
  exact EReal.coe_injective h

/-- Theorem 7(a) in a countable basis. The constraints are witnessed
by positive joint kernels with a prescribed overlap. Information uses
finite-section relative entropy, even for states of infinite entropy. -/
theorem separableOptimum (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (le : ∀ i j, i ≠ j → c i j ≤ 1) :
    ∃ G ∈ Feasible p c, (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) ∧
      IsGreatest {s : ℝ | ∃ R : Fin n → Density, overlapFeasible R c ∧ holevo R hp = s}
        (seriesEntropy G) ∧
      ∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i a, (x i a).im = 0) ∧
        gram p x = toComplex G ∧ overlapFeasible (extend (pureSignals u)) c ∧
        holevo (extend (pureSignals u)) hp = seriesEntropy G ∧
        ∀ (F : Type) [Fintype F] [DecidableEq F], n ≤ Fintype.card F →
          ∃ S : Ensemble n F, obeys S c ∧ S.chi hp = seriesEntropy G := by
  obtain ⟨G,h,best,cap⟩ := countableUpper hp sp sym le
  obtain ⟨x,u,real,e,o,v⟩ := real_signals hp sp h
  have f := liftFeasible hp h sym u e
  have t := (embeddedValue hp sp (pureSignals u)).trans v
  refine ⟨G,h,best,⟨⟨extend (pureSignals u),f,t⟩,?_⟩,x,u,real,e,f,t,?_⟩
  · rintro _ ⟨R,r,rfl⟩
    have b := cap R (overlapTransfer r)
    rw [informationEq hp sp] at b
    exact EReal.coe_le_coe_iff.mp b
  · intro F _ _ d
    obtain ⟨S,a,b⟩ := enlarge hp (pureSignals u) d
    refine ⟨S,?_,a.trans v⟩
    change ∀ i j, i ≠ j → c i j ≤ fidelities S i j
    rw [b]
    exact o

/-- A single real pure ensemble dominates all purification overlaps
at once and preserves or increases Holevo information. -/
theorem separableReplacement (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → Density) :
    ∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i a, (x i a).im = 0) ∧
      (∀ i j (w : ℕ → ℕ → ℂ) (s : ℝ), Joint (R i) (R j) w →
        HasSum (fun k => (w k k).re) s → s ≤ fidelities (pureSignals u) i j) ∧
      holevo R hp ≤ (pureSignals u).chi hp := by
  obtain ⟨x,u,real,f,v⟩ := replacement hp sp R
  rw [informationEq hp sp] at v
  exact ⟨x,u,real,fun i j _ _ h t => (overlapLe h t).trans (f i j),EReal.coe_le_coe_iff.mp v⟩

end SignalRead.Extension
