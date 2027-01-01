import GowdyBeamOffset

/-!
# A quantum clock carried by the compensating branch in exact polarized Gowdy gravity

The same projected states recover the two classical branches, the change of
the mean metric and its strictly positive correction for increasing area.
All temporal variables below are positive orbit areas.
-/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (low high phi gamma effective J beam einstein)
open Operator.Spectrum

theorem evolving (A h : ℝ) (s t : Time) :
    Physical.evolve s t (ψ A h s) = ψ A h t := evolve_comp _ _ _ _

theorem vacuum_metrics (A : ℝ) (i j : Four) :
    TendstoLocallyUniformlyOn (fun h =>
      metric (phi A (idx h)) (gamma A (idx h)) i j)
      (metric (low A).q (effective A) i j) small halfPlane := by
  intro u hu x hx
  obtain ⟨s,hs,he⟩ := Defect.metric_uniform A i j u hu x hx
  exact ⟨s,hs,idx_limit.eventually he⟩

/-- One amplitude, one family of initial vectors and one frequency scale
    for all areas and all the readouts. -/
structure Link (q A : ℝ) : Prop where
  amplitude : 0 < A
  charge : J A = q
  vacuum : ∀ h, Vacuum (phi A (idx h)) (gamma A (idx h)) ∧
    Toroidal (phi A (idx h)) (gamma A (idx h)) ∧
    CurvedSlices (phi A (idx h)) (gamma A (idx h))
  neutral : ∀ h t, ‖ψ A h t‖ = 1 ∧ ∀ δ, shift δ (ψ A h t).val = (ψ A h t).val
  trajectories : ∀ h s t, Physical.evolve s t (ψ A h s) = ψ A h t
  centered : ∀ t u v, Tendsto (fun h =>
    signal (joint h u v) (ψ A h t) - referenceSignal A h t u v) small (𝓝 0)
  low : ∀ t, Tendsto (fun h => fluxRead h 0 t (ψ A h t)) small (𝓝 q)
  high : ∀ t, Tendsto (fun h => fluxRead h (idx h+1) t (ψ A h t)) small (𝓝 (-q)) ∧
    Tendsto (fun h => energyRead h (idx h+1) t (ψ A h t)) small (𝓝 q)
  geometry : ∀ i j, TendstoLocallyUniformlyOn
    (fun h => metric (phi A (idx h)) (gamma A (idx h)) i j)
    (metric (Defect.low A).q (effective A) i j) small halfPlane
  source : ∀ (t : Time) (x : ℝ) (i j : Four),
    Tendsto (fun h => stress h t (ψ A h t) i j) small
      (𝓝 (einstein (Defect.low A).q (effective A) i j (t.val,x))) ∧
    einstein (Defect.low A).q (effective A) i j (t.val,x) = q/(2*t.val)*beam i*beam j
  change : ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b),
    Tendsto (fun h => risk (law ha hb A h) h (Beam.change (effective A) a b)) small (𝓝 0) ∧
    Beam.change (effective A) a b - Beam.change (Defect.low A).G a b = (b-a)*q
  cost : ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b),
    Tendsto (fun h => risk (bandLaw (strict zero_lt_one ha hb hab) (Set.Ioi 0) A h)
      h ((b-a)*q)) small (𝓝 0) ∧
    Tendsto (fun h => risk (slackLaw ha hb hab A h) h 0) small (𝓝 0)
  clock : ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b) {ε : ℝ}, 0 < ε →
    Tendsto (fun h => (experiment ha hb hab A h).real (bad (b-a) ε)) small (𝓝 0)

theorem link {A : ℝ} (hA : 0 < A) : Link (J A) A where
  amplitude := hA
  charge := rfl
  vacuum h := ⟨Defect.vacuum _ _,Defect.toroidal _ _,Defect.curved _ _ hA.ne'⟩
  neutral h t := ⟨unit A h t,(ψ A h t).property⟩
  trajectories := evolving A
  centered := Beam.centered hA
  low := low_flux hA
  high t := ⟨high_flux hA t,high_energy hA t⟩
  geometry := vacuum_metrics A
  source t x i j := by
    refine ⟨measurable_stress hA t i j x,?_⟩
    rw [Defect.effective_einstein A (t.val,x) t.property i j,J]
    dsimp only
    ring
  change ha hb := ⟨limiting_metric ha hb hA,excess A ha hb⟩
  cost ha hb hab := ⟨shell_risk ha hb hab hA (fun _ => Set.Ioi 0)
    (Eventually.of_forall fun _ => ⟨Nat.not_lt_zero _,Nat.succ_pos _⟩),sharp ha hb hab hA⟩
  clock ha hb hab := elapsed ha hb hab hA

theorem prescribed {q : ℝ} (hq : 0 < q) : Link q (Real.sqrt (2*q)) := by
  have he : J (Real.sqrt (2*q)) = q := by rw [J,Real.sq_sqrt (by positivity)]; ring
  exact Eq.mp (congrArg (fun u => Link u (Real.sqrt (2*q))) he)
    (link (A:=Real.sqrt (2*q)) (by positivity))

#print axioms evolving
#print axioms vacuum_metrics
#print axioms prescribed

end ADM.Gowdy.Beam
