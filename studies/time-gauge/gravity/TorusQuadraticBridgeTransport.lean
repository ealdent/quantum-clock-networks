import TorusQuadraticBridgeWhole
import TorusQuadraticBridgeBound

/-! Control of all clipped oscillator coordinates, including positions
in the homogeneous modes which have zero stiffness. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open Noise
open TorusQuantum (Mode)
open TorusAtlas.Clip (uniform_sections)

theorem full_limit {e : ChartState → ℝ} {G : ∀ S : Finset Site, Probe (Mode S)}
    (hg : ∀ S, Realizes β ρ w S t e (G S)) (ht : |t| ≤ a) (he : Continuous e)
    {M : Probe AllMode} (hM : ∀ z, M.value z = e (weaken (phasePoint β ρ w t z))) :
    Tendsto (fun S => (full β (G S)).op) atTop (𝓝 M.op) := by
  refine limit_form (X:=fun S => full β (G S)) fun ε hε => ?_
  filter_upwards [uniform_sections (s:=s) (a:=a) he.continuousOn ε hε] with S hS z
  rw [full_value (hg S),hM]
  exact (Real.dist_eq _ _ ▸ hS _ (Noise.point_mem β ρ w ht z)).le

theorem mass_comm {J : ℝ} (w : Window u a) (ρ : TorusQuantum.Width) (ht : |t| ≤ a)
    (hm : Pair.Matched s β) (hj : ClipBound a J) (x : Fock AllMode) :
    |expect (bracket β.hbar (positionProbe β ρ w).op (meter β ρ w t).op) x| ≤
      massPrice s a ρ J * expect (meter β ρ w t).op x := by
  choose F hf using fun S => realize β ρ w S ht (e:=position)
    (fun _ _ => position_smooth.contDiffAt)
  choose G hg using fun S => realize β ρ w S ht (e:=quad 1)
    (fun _ _ => (quad_smooth 1).contDiffAt)
  have h₁ := full_limit hf ht position_smooth.continuous (M:=positionProbe β ρ w)
    (position_value _ _ _ _)
  have h₂ := full_limit hg ht (quad_smooth 1).continuous (M:=meter β ρ w t)
    (fun z => by rw [meter_value,energy,quad_one])
  have hd := ((h₁.mul h₂).sub (h₂.mul h₁)).const_smul (Complex.I / (β.hbar:ℂ))
  have hc : Continuous (fun A : Fock AllMode →L[ℂ] Fock AllMode => expect A x) := by
    unfold expect
    fun_prop
  exact le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hd).abs
    ((hc.continuousAt.tendsto.comp h₂).const_mul (massPrice s a ρ J))
    (Eventually.of_forall fun S => mass_section (hf S) (hg S) ht hm hj x)

private theorem scaled_comm (F G : Fock AllMode →L[ℂ] Fock AllMode) (b h : ℝ)
    (x : Fock AllMode) :
    expect (bracket h ((b:ℂ) • (G - F)) G) x = (-b) * expect (bracket h F G) x := by
  have he : bracket h ((b:ℂ) • (G - F)) G = ((-b:ℝ):ℂ) • bracket h F G := by
    rw [bracket,smul_mul_assoc,mul_smul_comm,← smul_sub,sub_mul,mul_sub,
      sub_sub_sub_cancel_left,← neg_sub,smul_neg,smul_neg,Complex.ofReal_neg,neg_smul,
      bracket,smul_comm]
  rw [he,expect,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
  rfl

def price (s c a : ℝ) (ρ : TorusQuantum.Width) (J : ℝ) :=
  exp (s+a) / |c| * massPrice s a ρ J

theorem oscillator_comm {J : ℝ} (w : Window u a) (ρ : TorusQuantum.Width)
    (ht : |t| ≤ a) (hm : Pair.Matched s β) (hj : ClipBound a J) (x : Fock AllMode) :
    |expect (bracket β.hbar (oscillator β ρ w t).op (meter β ρ w t).op) x| ≤
      price s c a ρ J * expect (meter β ρ w t).op x := by
  rw [oscillator_op,scaled_comm,abs_mul,abs_neg,abs_div,abs_neg,
    abs_of_pos (Real.exp_pos _),price,mul_assoc]
  exact mul_le_mul (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ht).2])) (abs_nonneg _))
    (mass_comm w ρ ht hm hj x) (abs_nonneg _) (by positivity)

def load (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x : ↥neutral) (t : ℝ) : ℝ :=
  expect (meter β ρ w t).op (path β ρ w x t)

theorem load_growth (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C > (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x : ↥neutral, ‖x‖ ≤ 1 → ∀ t, |t| ≤ a →
        load β ρ w x t ≤ C * Noise.loadEnergy β ρ w x 0 := by
  obtain ⟨J,_,hj⟩ := clip_derivative_cap w.pos
  refine ⟨exp ((4 + price s c a ρ J) * a), Real.exp_pos _,?_⟩
  intro β hm x hx t ht
  rw [show Noise.loadEnergy β ρ w x 0 = load β ρ w x 0 by
    rw [Noise.loadEnergy,load,path_start,fock_start]]
  refine Noise.gronwall ?_ ht
  intro r hr
  have hd := meter_deriv β ρ w r
  have hdy (y : Fock AllMode) : HasDerivAt (fun t => (meter β ρ w t).op y)
      (((-4 * inertia (s+r)) • (mom β ρ w).op) y) r :=
    ((ContinuousLinearMap.apply ℂ (Fock AllMode) y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hd
  have h := heisenberg (B:=fun t => (meter β ρ w t).op)
    (R:=(-4 * inertia (s+r)) • (mom β ρ w).op)
    (oscillator β ρ w r).symmetric (path_deriv β ρ w hx r) hdy (C:=‖(meter β ρ w r).op‖+1)
    (hd.continuousAt.norm.eventually (ge_mem_nhds (by linarith)))
  refine ⟨_,h,?_⟩
  rw [expect,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (meter_bound β ρ w r _)
    (oscillator_comm w ρ hr hm hj _))

#print axioms mass_comm
#print axioms oscillator_comm
#print axioms load_growth
end ADM.Quantum.Osgood.Quadratic
