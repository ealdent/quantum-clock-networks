import LapseFirstCover

/-! # Any nonzero volume lives on the zero set of the lapse covector -/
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

/-- No restriction is imposed on the field where it has zero volume, or on
samples absent from this state. -/
def Supported (x : Torus.State μ F) (d : Cap.Density Ω) (l m : R) :=
  ∀ᵐ z ∂μ, x z ≠ 0 → ∀ᵐ y ∂Cap.ν, d.v z y ≠ 0 →
    ∀ i, Cap.sample (l * chart.d i m - m * chart.d i l) y = 0

omit [InnerProductSpace ℂ F] in
theorem support {x : Torus.State μ F} (hl : ∀ Q : Patch l m, Blank Q d x)
    (hm : ∀ Q : Patch m l, Blank Q d x) : Supported x d l m := by
  filter_upwards [cover hl,cover hm] with z h g hx
  filter_upwards [h hx,g hx] with y hy gy hd i
  by_contra he
  have hv : nonparallel l m i (Cap.loc y) := he
  have hv' : nonparallel m l i (Cap.loc y) := by
    rw [nonparallel,← neg_sub,map_neg,neg_ne_zero]
    exact hv
  apply he
  have a : eval (Cap.loc y) l = 0 := hy hd i hv
  have b : eval (Cap.loc y) m = 0 := gy hd i hv'
  simp [Cap.sample,map_sub,map_mul,a,b]

omit [InnerProductSpace ℂ F] in
theorem everywhere {x : Torus.State μ F} (hx : x ≠ 0)
    (hp : ∀ᵐ z ∂μ, x z ≠ 0 → ∀ᵐ y ∂Cap.ν, d.v z y ≠ 0)
    (hs : Supported x d l m) (i : Fin 3) :
    l * chart.d i m - m * chart.d i l = 0 := by
  by_contra he
  apply hx
  apply Lp.ext
  filter_upwards [hp,hs,Lp.coeFn_zero F 2 μ] with z hz hs' h₀
  rw [h₀,Pi.zero_apply]
  by_contra ha
  let p := l * chart.d i m - m * chart.d i l
  have hh : ∀ᵐ y ∂Cap.ν, Cap.sample (p*p) y = 0 := by
    filter_upwards [hz ha,hs' ha] with y hy hs''
    have hu : eval (Cap.loc y) p = 0 := hs'' hy i
    rw [Cap.sample,map_mul,hu,zero_mul]
  exact he (avg_square p (by rw [← Cap.sample_avg]; exact integral_eq_zero_of_ae hh))

theorem rough (h : One.Readout u (One.field d))
    (hl : Contact u d l κ) (hm : Contact u d m κ)
    (ha : Matched l m u) (hk : κ ≠ 0)
    (hs : Spatial u l m (One.field d) D β) (hd : OrderOne u.ψ.val D) :
    Supported u.ψ.val d l m := by
  exact support (fun Q => blank Q h hl ha hk hd (edges _ h hs))
    (fun Q => blank Q h hm (matched_swap ha) hk hd (edges _ h hs.reverse))

theorem parallel (hx : u.ψ.val ≠ 0)
    (hp : ∀ᵐ z ∂μ, u.ψ.val z ≠ 0 → ∀ᵐ y ∂Cap.ν, d.v z y ≠ 0)
    (h : One.Readout u (One.field d))
    (hl : Contact u d l κ) (hm : Contact u d m κ)
    (ha : Matched l m u) (hk : κ ≠ 0)
    (hs : Spatial u l m (One.field d) D β) (hd : OrderOne u.ψ.val D)
    (i : Fin 3) : l * chart.d i m - m * chart.d i l = 0 :=
  everywhere hx hp (rough h hl hm ha hk hs hd) i

#print axioms support
#print axioms everywhere
#print axioms rough
#print axioms parallel

end ADM.LapseShell.First
