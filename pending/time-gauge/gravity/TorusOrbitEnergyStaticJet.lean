import TorusOrbitEnergyStaticThin

/-! # The exact spatial derivative and control of all representative slots -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusAtlas (weaken_apply weakCoord_apply)
open LatticeAtlas (lighter lighter_apply)
variable {L : ℝ}

theorem static_path (M : Margin u a e) (h : StaticBounds u a e L)
    (ht : 0 ≤ T) (ht' : T ≤ a) :
    StrongPath T M.window (staticEnergy u e) (fun _ => (e,0)) (fun _ => 0) := by
  have hz : ‖(0 : Coord)‖ ≤ a/4 :=
    by rw [norm_zero]; exact div_nonneg M.pos.le (by norm_num)
  have hx : ‖((e,0) : Coord)‖ ≤ a/4 := by simpa using M.small
  refine ⟨ht,ht',fun _ _ => hx,fun _ _ => hz,continuousOn_const,continuousOn_const,
    static_origin M (r:=s) (by simpa using M.pos.le),fun _ _ _ _ hd => E_pos M h hd,
    softSlots,softSlots,?_⟩
  intro t _ q m hd
  obtain ⟨h₁,h₂⟩ := (E_decomp M h hd).2
  exact ⟨soft_control h₁,soft_control (by rw [sub_zero]; exact h₂)⟩

def staticJet (u : Atlas s c) (e : Hom) (d : ChartState) :=
  energyJet (staticEnergy u e) (weaken d)

theorem static_direction (M : Margin u a e) (hd : d ∈ domain s a)
    (v : ChartState) (hv : v.1 = 0) :
    staticJet u e d v = 2 * staticA u e d v +
      fderiv ℝ softMass (weakCoord (perturb e d).2.1) (weakCoord v.2.1) +
      fderiv ℝ softMass (weakCoord d.2.2) (weakCoord v.2.2) := by
  have he := (static_smooth M (mem_compactSet hd)).differentiableAt (by norm_num)
  have ht := (M.center.test_smooth M.window softMass_smooth (-c/2)
    (mem_compactSet hd)).differentiableAt (by norm_num)
  have hq := ht.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (chart_direction (weaken d) (weaken v)) (by simp)
  have h₁ := he.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (chart_direction (weaken d) (weaken v)) (by simp)
  have hp : HasDerivAt (fun t : ℝ => weakCoord d.2.2 + t • weakCoord v.2.2)
      (weakCoord v.2.2) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (weakCoord v.2.2)).const_add (weakCoord d.2.2)
  have h₂ := ((softMass_smooth.contDiffAt (x:=weakCoord d.2.2)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  refine (h₁.unique (hq.add h₂)).trans (congrArg (· + _) ?_)
  change energyJet (quadratic u (-c/2) (staticBase e) softMass) (weaken d) v = _
  rw [M.center.test_direction M.window softMass_smooth _ hd _ hv,static_linear M (domain_iff.mp hd).1,
    static_displace,ContinuousLinearMap.smul_apply,smul_eq_mul,← mul_assoc,
    show (-c/2)*(-4/c)=2 by field_simp [u.branch]; ring]
  rfl

def penaltyJet (u : Atlas s c) (e : Hom) (d : ChartState) :=
  staticJet u e d - (2:ℝ) • staticA u e d

theorem penalty_tests (M : Margin u a e) (hd : d ∈ domain s a) (b : Band) (k : Fin 2) :
    penaltyJet u e d (0,basisBand b k,0) = (1/bandFreq b^8) *
      (2 * bandRead (thin (perturb e d).2.1) b k) ∧
    penaltyJet u e d (0,0,basisBand b k) = (1/bandFreq b^8) *
      (2 * bandRead (thin d.2.2) b k) := by
  constructor <;> rw [penaltyJet,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,static_direction M hd _ rfl] <;> simp only [map_zero,softMass_test] <;> ring

#print axioms static_path
#print axioms static_direction
#print axioms penalty_tests
end ADM.Quantum.Osgood
