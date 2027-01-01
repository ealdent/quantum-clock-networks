import GowdySingleClose

/-! # Any reliable reader of an infinite endpoint family needs escaping inputs

A single physical test vector would have to give large confidence on
arbitrarily many disjoint outcome sets if the launch retained nonzero
overlap with it. Only the continuous unitary dependence is used.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Endpoints.Tomography (logs logs_injective)
open scoped Classical

theorem separated {N : ℕ} {p : Fin N → Point} (hp : Function.Injective p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → 2*δ ≤ dist (logs (p i)) (logs (p j)) := by
  have h : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2*d ≤ dist (logs (p i)) (logs (p j)) := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => (h e).elim
    have hh : 0 < dist (logs (p i)) (logs (p j)) :=
      dist_pos.mpr fun h => e (hp (logs_injective h))
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos hh))] with d hd
    exact fun _ => by linarith only [hd]
  exact ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and h).exists

theorem Reader.rare {N : ℕ} {a : ℝ} (ha : 0 < a) (hN : 1/a < N)
    {p : Fin N → Point} {δ : ℝ} (hd : ∀ i j, i ≠ j → 2*δ ≤ dist (logs (p i)) (logs (p j)))
    (R : Reader) {v : fixed} (hv : ‖v‖ = 1) :
    ∃ i, R.device.mass v (missed R.table (p i) δ)ᶜ ≤ a := by
  let G (i : Fin N) := (missed R.table (p i) δ)ᶜ
  have he : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint G := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    have hh (k : Fin N) (h : b ∈ G k) : dist (logs (p k)) (R.table b) < δ := by
      exact lt_of_not_ge (fun e => Finset.mem_compl.mp h
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
    linarith only [hd i j hij,hh i hb,hh j hb',dist_triangle_right (logs (p i)) (logs (p j)) (R.table b)]
  have h : ∑ i, R.device.mass v (G i) ≤ ∑ _ : Fin N, a := by
    unfold Instrument.mass
    rw [←Finset.sum_biUnion he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (R.device.mass_bounds hv _).2.trans ((div_lt_iff₀ ha).mp hN).le
  have hn : 0 < N := by exact_mod_cast (show (0:ℝ) < N from (one_div_pos.mpr ha).trans hN)
  letI : NeZero N := ⟨hn.ne'⟩
  obtain ⟨i,_,e⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨i,e⟩

/-- No input with substantial overlap against a preassigned vector
can work uniformly at the resulting accuracy and confidence. -/
theorem escape_bound {K : Set Point} (hc : IsCompact (closure K)) (hi : K.Infinite)
    {v : fixed} (hv : ‖v‖ = 1) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x : fixed) (_ : ‖x‖ = 1) (R : Reader),
      (∀ z ∈ K, R.failure x z δ < a) → ‖⟪x,v⟫_ℂ‖^2 ≤ 10*a := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/a)
  obtain ⟨b,p,hp,h⟩ := many_close hc hi v ha N
  obtain ⟨δ,hδ,hd⟩ := separated hp
  refine ⟨δ,hδ,fun x hx R hR => ?_⟩
  have hu (z : Point) (y : fixed) (hy : ‖y‖ = 1) : ‖evolve z.1 z.2 y‖ = 1 :=
    ((evolve z.1 z.2).norm_map y).trans hy
  obtain ⟨i,he⟩ := R.rare ha hN hd (hu b v hv)
  let z := p i
  let F := missed R.table z δ
  let A := evolve z.1 z.2
  have h₁ : R.device.mass (A x) F < a := hR _ (h i).1
  have h₂ : R.device.mass (evolve b.1 b.2 v) Fᶜ ≤ a := he
  have h₃ : ‖A v - evolve b.1 b.2 v‖^2 < a := (h i).2
  have h₄ := R.device.nearby (A v) (evolve b.1 b.2 v) Fᶜ
  rw [← A.inner_map_map x v]
  have hs : ‖⟪A x,A v⟫_ℂ‖^2 ≤ 2 * R.device.mass (A x) F + 2 * R.device.mass (A v) Fᶜ :=
    R.device.overlap_event (hu z x hx) (hu z v hv) _
  linarith only [hs,h₁,h₂,h₃,h₄]

#print axioms Reader.rare
#print axioms escape_bound

end ADM.Gowdy.Single
