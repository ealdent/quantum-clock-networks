import LapseMatchNextTail

/-! # A necessary signed contribution and the parallel-lapse consequence -/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {s : Array 1 E} {J : Cut E}

/-- Any one-sided order-zero upper bound on total flux forces the
discarded part to be eventually more negative than every such square. -/
theorem necessary (hr : Superquadratic (view J.keep s)) (hb : Controlled s) (C : ℝ) :
    ∀ᶠ N in atTop, Band.fluxSum (view J.drop s) N < -(C * (1+Band.harmonic N)^2) := by
  obtain ⟨B,hB⟩ := hb
  filter_upwards [hr (C+|B|),Band.harmonic_diverges.eventually (eventually_ge_atTop 0)]
    with N hp hq
  have hu := hB N
  rw [← split_flux J s N] at hu
  have hh : B * (1+Band.harmonic N) ≤ |B| * (1+Band.harmonic N)^2 :=
    mul_le_mul (le_abs_self B) (by nlinarith only [hq]) (by positivity) (abs_nonneg _)
  linarith only [hu,hp,hh]
end

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} {d : Cap.Density Ω} {κ : ℝ}

variable {J : Cut (Torus.State μ F)} {q : Cap.Ensemble Ω}

theorem parallel (hx : u.ψ.val ≠ 0) (h : One.Acts u q)
    (hl : Contact u q.volume l κ) (hm : Contact u q.volume m κ)
    (ha : Separates J u l m) (hb : FiniteCurrent J u l m)
    (hk : κ ≠ 0) (ho : OrderZero u l m) (i : Fin 3) :
    l * chart.d i m - m * chart.d i l = 0 := by
  have hr : One.Readout u q.A := ⟨fun p x => by
      simpa only [One.evalCap,q.value] using h p x,
    fun z p => by simpa using q.cs z p⟩
  apply eval_ext
  intro x
  rw [map_zero]
  by_contra he
  by_cases hv : eval x l = 0
  · have hq : eval x m ≠ 0 := by
      intro hy
      simp [map_sub,map_mul,hv,hy] at he
    have hs : nonparallel m l i x := by
      rw [nonparallel,← neg_sub,map_neg,neg_ne_zero]
      exact he
    obtain ⟨P⟩ := locate hs hq
    exact incompatible (rise P hr hm ha.swap hb.swap (charged P (active P q hx) hk))
      (ho.swap.control P)
  obtain ⟨P⟩ := locate (show nonparallel l m i x from he) hv
  exact incompatible (rise P hr hl ha hb (charged P (active P q hx) hk)) (ho.control P)

variable [CompleteSpace F] {β : ℝ}

/-- No reality or cyclicity assumption. Only the component in the
closed real span of velocity discrepancies is tested for order zero. -/
theorem metric (hx : u.ψ.val ≠ 0) (h : One.Acts u q) (sl : Rows u l) (sm : Rows u m)
    (hl : Contact u q.volume l κ) (hm : Contact u q.volume m κ)
    (hb : FiniteCurrent (remove (Misses u l m)) u l m) (hk : κ ≠ 0)
    (hs : Spatial u l m q.A (q.D l m) β)
    (hi : Integrable (fun z => variation q l m z * ρ u.ψ.val z) μ)
    (i : Fin 3) : l * chart.d i m - m * chart.d i l = 0 := by
  have hr : One.Readout u q.A := ⟨fun p x => by
      simpa only [One.evalCap,q.value] using h p x,
    fun z p => by simpa using q.cs z p⟩
  exact parallel hx h hl hm (separate hr sl sm hl hm) hb hk
    (hs.order_zero hr (current_bound q l m) hi) i

#print axioms necessary
#print axioms parallel
#print axioms metric

end ADM.LapseShell.Dual.Split
