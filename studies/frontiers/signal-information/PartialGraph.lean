import Frontiers.signal_information.extensions.Replacement

/-! Explicit partially specified graphs. Free scalar entries may even
be negative. No positivity constraint is placed on individual free entries. -/
namespace SignalRead
open SignalInfo SignalLab Matrix Finset
noncomputable section

variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
variable {edge : Fin n → Fin n → Prop} [DecidableRel edge]

def fill (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (c : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if edge i j then c i j else -1

def partialGram (p : Fin n → ℝ) (edge : Fin n → Fin n → Prop)
    (c : Fin n → Fin n → ℝ) (G : RMat (Fin n)) : Prop :=
  G.PosSemidef ∧ (∀ i, G i i = p i) ∧
  ∀ i j, i ≠ j → edge i j → Real.sqrt (p i * p j) * c i j ≤ G i j

def edgeBounds {E : Type} [Fintype E] [DecidableEq E]
    (R : Ensemble n E) (edge : Fin n → Fin n → Prop) (c : Fin n → Fin n → ℝ) :=
  ∀ i j, i ≠ j → edge i j → c i j ≤ root (R.state i) (R.state j)

theorem entry_bound (hp : ∀ i, 0 < p i) {G : RMat (Fin n)}
    (ps : G.PosSemidef) (diag : ∀ i, G i i = p i) (i j : Fin n) :
    |G i j| ≤ Real.sqrt (p i * p j) := by
  obtain ⟨x,u,g,_⟩ := realize hp ps diag
  have a := root_le ((pureSignals u).ps i) ((pureSignals u).ps j)
    ((pureSignals u).tr i) ((pureSignals u).tr j)
  rw [pure_root,closeness] at a
  have b := gram_norm hp x i j
  rw [g,toComplex,Matrix.map_apply,Complex.norm_real,Real.norm_eq_abs] at b
  exact b.trans_le (mul_le_of_le_one_right (Real.sqrt_nonneg _) a)

theorem free_entries (hp : ∀ i, 0 < p i) {G : RMat (Fin n)} :
    G ∈ Feasible p (fill edge c) ↔ partialGram p edge c G := by
  constructor
  · rintro ⟨ps,d,b⟩
    refine ⟨ps,d,fun i j ne e => ?_⟩
    simpa [fill,e] using b i j ne
  · rintro ⟨ps,d,b⟩
    refine ⟨ps,d,fun i j ne => ?_⟩
    by_cases e : edge i j
    · simpa [fill,e] using b i j ne e
    · simpa [fill,e] using (abs_le.mp (entry_bound hp ps d i j)).1

theorem free_states {E : Type} [Fintype E] [DecidableEq E] {R : Ensemble n E} :
    obeys R (fill edge c) ↔ edgeBounds R edge c := by
  constructor
  · intro h i j ne e
    simpa [fill,e] using h i j ne
  · intro h i j ne
    by_cases e : edge i j
    · simpa [fill,e] using h i j ne e
    · simpa [fill,e] using (neg_nonpos.mpr zero_le_one).trans (root_ge (R.state i) (R.state j))

theorem graph [NeZero n] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (undirected : ∀ i j, edge i j → edge j i)
    (sym : ∀ i j, edge i j → c i j = c j i) (le : ∀ i j, i ≠ j → edge i j → c i j ≤ 1) :
    ∃ G, partialGram p edge c G ∧ (∀ i j, 0 ≤ G i j) ∧
      (∀ H, partialGram p edge c H → seriesEntropy H ≤ seriesEntropy G) ∧
      (∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble n E),
        edgeBounds R edge c → R.chi hp ≤ seriesEntropy G) ∧
      ∃ (x : Vectors n n) (u : Units x), (∀ i a, (x i a).im = 0) ∧
        gram p x = toComplex G ∧ edgeBounds (pureSignals u) edge c ∧
        (pureSignals u).chi hp = seriesEntropy G := by
  have eq (i j : Fin n) : fill edge c i j = fill edge c j i := by
    by_cases e : edge i j
    · simp [fill,e,undirected i j e,sym i j e]
    · simp [fill,e,mt (undirected j i) e]
  have b (i j : Fin n) (ne : i ≠ j) : fill edge c i j ≤ 1 := by
    unfold fill
    split
    · exact le i j ne ‹_›
    · norm_num
  obtain ⟨G,h,best,pos,cap⟩ := closed_bound hp sp eq b
  obtain ⟨x,u,r,g,o,v⟩ := real_signals hp sp h
  refine ⟨G,(free_entries hp).mp h,pos,fun H f => best H ((free_entries hp).mpr f),?_,
    x,u,r,g,free_states.mp o,v⟩
  intro E _ _ _ R r
  exact cap E R (free_states.mpr r)

end
end SignalRead
