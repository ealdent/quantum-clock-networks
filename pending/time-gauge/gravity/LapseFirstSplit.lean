import LapseFirstMismatch
import LapseFirstMetric

/-! # Only a large negative projected current can conceal a varying ratio -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {l m : R} (P : Patch l m)

open Dual.Split
variable {J : Cut (Torus.State μ F)}

/-- All sufficiently large dyadic bands require this negative contribution.
Only a joint order-one estimate is needed on the full spatial current. -/
theorem forced (h : One.Readout u (One.field d))
    (hc : Contact u d l κ) (ha : Separates J u l m)
    (hk : κ ≠ 0) (hs : Spatial u l m (One.field d) D β)
    (hd : OrderOne u.ψ.val D) (hv : ¬ Blank P d u.ψ.val) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, shell (view J.drop ((squared P).probes u)) n <
      -((n:ℝ) * (C * (1+Band.harmonic n)^2)) := by
  have hv' : ¬ Blank (squared P) d u.ψ.val := by
    intro he
    apply hv
    filter_upwards [he] with z hz hx
    filter_upwards [hz hx] with y hy hw
    apply hy
    rw [squared_w,Cap.sample,map_pow]
    exact pow_ne_zero _ hw
  obtain ⟨B,hB,hb⟩ := distribution_bound P hd (edges _ h hs)
  exact negative_shell (retained_square _ h hc ha (charged _ hv' hk)) hB hb C

theorem residual_blank (h : One.Readout u (One.field d))
    (hc : Contact u d l κ) (ha : Separates J u l m)
    (hb : FiniteCurrent J u l m) (hk : κ ≠ 0) (hs : Spatial u l m (One.field d) D β)
    (hd : OrderOne u.ψ.val D) : Blank P d u.ψ.val := by
  have hv : Blank (squared P) d u.ψ.val := by
    by_contra hx
    exact not_rises P hd (edges _ h hs)
      (rise _ h hc ha hb (charged _ hx hk))
  filter_upwards [hv] with z hz hx
  filter_upwards [hz hx] with y hy hw
  apply hy
  rw [squared_w,Cap.sample,map_pow]
  exact pow_ne_zero _ hw

theorem residual_support (h : One.Readout u (One.field d))
    (hl : Contact u d l κ) (hm : Contact u d m κ) (ha : Separates J u l m)
    (hb : FiniteCurrent J u l m) (hk : κ ≠ 0)
    (hs : Spatial u l m (One.field d) D β) (hd : OrderOne u.ψ.val D) :
    Supported u.ψ.val d l m := by
  exact support (fun Q => residual_blank Q h hl ha hb hk hs hd)
    (fun Q => residual_blank Q h hm ha.swap hb.swap hk hs.reverse hd)

variable [CompleteSpace F]
theorem projected (h : One.Readout u (One.field d)) (sl : Rows u l) (sm : Rows u m)
    (hl : Contact u d l κ) (hm : Contact u d m κ)
    (hb : FiniteCurrent (remove (Misses u l m)) u l m) (hk : κ ≠ 0)
    (hs : Spatial u l m (One.field d) D β) (hd : OrderOne u.ψ.val D) :
    Supported u.ψ.val d l m :=
  residual_support h hl hm (separate h sl sm hl hm) hb hk hs hd

#print axioms forced
#print axioms residual_blank
#print axioms residual_support
#print axioms projected

end ADM.LapseShell.First
