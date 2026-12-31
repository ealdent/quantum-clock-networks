import LapseDressDetect

/-! # The weighted kinetic symbol and field-dependent shift at a sample -/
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

variable (q : Cap.Ensemble Ω) (B : L)

def target (z : Ω) := region.read (q.metricAt z) B * Cap.γ (q.metricAt z)
def frozen (l : R) (z : Ω) := l * region.read (q.metricAt z) B
def variation (l m : R) (z : Ω) := q.D (frozen q B l z) (frozen q B m z) z
def cost (l m : R) (z : Ω) := First.shiftCost q (frozen q B l z) (frozen q B m z) z

theorem target_pos (hp : Positive B) (z : Ω) (y : Point) : 0 < eval y (target q B z) := by
  rw [target,map_mul]
  exact mul_pos (hp _ _) (Cap.γ_positive _ _)

theorem symbol (z : Ω) (l p r : R) :
    -2 * avg (Symbol.contract (Cap.covector (q.metricAt z) p)
      (Symbol.A (g (q.metricAt z)) (frozen q B l z) (Cap.covector (q.metricAt z) r))) =
    (3/4:ℝ) * avg (l*p*r * target q B z) := by
  rw [Cap.kinetic,frozen,target,Cap.γ]
  congr 2
  ring

theorem actual_shift (l m p : R) (z : Ω) :
    variation q B l m z p =
      region.calculus.value (q.metricAt z) ((Half.shiftBy (B^2) l m).S (Cap.insertion p)) := by
  rw [variation,q.response,(deform _ _).value,(Half.shiftBy _ _ _).value,
    Half.shift_square,deform_X,frozen,frozen,Half.scale_shift]

variable {q B}
omit [InnerProductSpace ℂ F] in
theorem order {x : Torus.State μ F}
    (hi : Integrable (fun z => cost q B l m z * ρ x z) μ) :
    First.OrderOne x (variation q B l m) := by
  exact First.order_of_flow (Eventually.of_forall (fun z =>
    First.metric_flow q (frozen q B l z) (frozen q B m z) z)) hi

theorem positive_pair [CompleteSpace F] (hx : u.ψ.val ≠ 0) (h : One.Acts u q)
    (sl : Rows u l) (sm : Rows u m) (hp : Positive B)
    (hl : Diagonal u (target q B) l κ) (hm : Diagonal u (target q B) m κ)
    (hb : FiniteCurrent (remove (Misses u l m)) u l m) (hk : κ ≠ 0)
    (hs : Spatial u l m q.A (variation q B l m) β)
    (hi : Integrable (fun z => cost q B l m z * ρ u.ψ.val z) μ) (i : Fin 3) :
    l * chart.d i m - m * chart.d i l = 0 := by
  have hr : One.Readout u q.A := ⟨fun p x => by
      simpa only [One.evalCap,q.value] using h p x,
    fun z p => by simpa using q.cs z p⟩
  exact pair hx hr hl hm hk (target_pos q B hp) (split hr sl sm hl hm) hb hs (order hi) i

#print axioms target_pos
#print axioms symbol
#print axioms actual_shift
#print axioms order
#print axioms positive_pair

end ADM.LapseShell.Dressing
