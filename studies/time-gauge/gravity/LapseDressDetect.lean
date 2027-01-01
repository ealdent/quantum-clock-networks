import LapseDressPolar

/-! # Any strictly positive metric multiplier is detected -/
noncomputable section
namespace ADM.LapseShell.Dressing
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Wheeler MovingGauge.Horizontal.Kinetic.Bounded

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {T : Ω → R} {l m : R} (P : Patch l m)

open Dual.Split

open First (OrderOne squared edges not_rises)
variable {J : Cut (Torus.State μ F)}

theorem grows (hx : u.ψ.val ≠ 0) (h : One.Readout u A)
    (hl : Diagonal u T l κ) (hk : κ ≠ 0) (hp : ∀ z y, 0 < eval y (T z))
    (ha : Separates J u l m) : Superquadratic (view J.keep (P.probes u)) := by
  obtain ⟨b,hb,hs⟩ := detected P hx h hl hk hp
  refine exceeds hb (fixed_nn P u) ?_ (A:=mark P u) ?_ (retained_total P h ha)
  · exact fun n => (same_signal J P u ha.tests n).trans (hs n)
  · exact fun N => (sum_le_sum fun _ _ => keep_power J _).trans (marks P h N)

theorem exclude (hx : u.ψ.val ≠ 0) (h : One.Readout u (One.field d))
    (hl : Diagonal u T l κ) (hk : κ ≠ 0) (hp : ∀ z y, 0 < eval y (T z))
    (ha : Separates J u l m) (hb : FiniteCurrent J u l m)
    (hs : Spatial u l m (One.field d) D β) (hd : OrderOne u.ψ.val D) :
    ¬ Nonempty (Patch l m) := by
  rintro ⟨Q⟩
  have hh := grows (squared Q) hx h hl hk hp ha
  exact not_rises Q hd (edges _ h hs)
    (from_lower hh.rises (finite_lower _ h hb))

theorem pair (hx : u.ψ.val ≠ 0) (h : One.Readout u (One.field d))
    (hl : Diagonal u T l κ) (hm : Diagonal u T m κ)
    (hk : κ ≠ 0) (hp : ∀ z y, 0 < eval y (T z))
    (ha : Separates J u l m) (hb : FiniteCurrent J u l m)
    (hs : Spatial u l m (One.field d) D β) (hd : OrderOne u.ψ.val D)
    (i : Fin 3) : l * chart.d i m - m * chart.d i l = 0 := by
  apply eval_ext
  intro x
  rw [map_zero]
  by_contra he
  by_cases hv : eval x l = 0
  · have hq : eval x m ≠ 0 := by
      intro hy
      simp [map_sub,map_mul,hv,hy] at he
    have hn : nonparallel m l i x := by
      rw [nonparallel,← neg_sub,map_neg,neg_ne_zero]
      exact he
    exact exclude hx h hm hk hp ha.swap hb.swap hs.reverse hd (locate hn hq)
  exact exclude hx h hl hk hp ha hb hs hd (locate (show nonparallel l m i x from he) hv)

#print axioms grows
#print axioms exclude
#print axioms pair

end ADM.LapseShell.Dressing
