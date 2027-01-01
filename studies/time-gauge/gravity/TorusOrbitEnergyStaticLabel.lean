import TorusOrbitEnergyStaticTransport

/-! # The exact nonzero static Einstein labels and their trivial translation orbits -/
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
variable {E W : ℝ}
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels Initialized Localized)
variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

def staticLabel (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (e : Hom) :=
  Packet.Chart.canonical β ρ (e,0) 0

theorem staticLabel_injective (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Function.Injective (staticLabel β ρ) := by
  intro e e' he
  have h := congrArg (TorusAtlas.Clip.rawQ β ρ 1) he
  rw [staticLabel,staticLabel,Packet.Chart.rawQ_canonical,Packet.Chart.rawQ_canonical] at h
  exact congrArg Prod.fst h

theorem staticLabel_none (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (e : Hom)
    (i : Site) (k : Bool) : staticLabel β ρ e (.inr (i,k)) = 0 := by
  rw [staticLabel,Packet.Chart.canonical_eq]
  cases k <;> apply Complex.ext <;> simp [TorusAtlas.Clip.encode,TorusAtlas.Clip.qr,TorusAtlas.Clip.pi]

theorem staticLabel_hom (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (e : Hom)
    (g : Fin 5) : staticLabel β ρ e (.inl g) = (ρ.val * e g / Real.sqrt 2 : ℝ) := by
  rw [staticLabel,Packet.Chart.canonical_eq]
  apply Complex.ext <;> simp [TorusAtlas.Clip.encode,Packet.Chart.unitFrame]

theorem staticLabel_zero (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    staticLabel β ρ 0 = 0 := by
  funext j
  rcases j with g|⟨i,k⟩
  · simp [staticLabel_hom]
  exact staticLabel_none _ _ _ _ _

theorem staticLabel_nonzero (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (he : e ≠ 0) :
    staticLabel β ρ e ≠ 0 := by
  rw [← staticLabel_zero β ρ]
  exact (staticLabel_injective β ρ).ne he

theorem staticLabel_square (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (e : Hom) :
    Packet.SquareSummable (staticLabel β ρ e) := by
  classical
  refine summable_of_ne_finset_zero
    (s := (Finset.univ : Finset (Fin 5)).image (Sum.inl : Fin 5 → AllMode)) ?_
  rintro (g|⟨i,k⟩) hj
  · exact (hj (Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩)).elim
  simp [staticLabel_none]

theorem staticLabel_turn (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (e : Hom)
    (j : I) (t : ℝ) : AntiWick.turn (AntiWick.Infinite.component j) t (staticLabel β ρ e) =
      staticLabel β ρ e := by
  funext i
  rcases i with g|⟨i,k⟩
  · simp [AntiWick.turn,Bargmann.phase,AntiWick.Infinite.component]
  simp [AntiWick.turn,staticLabel_none]

theorem staticLabel_orbit (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (e : Hom)
    (f : Labels → ℝ) : Packet.orbit f (staticLabel β ρ e) = f (staticLabel β ρ e) := by
  have circ (j : I) (g : Labels → ℝ) :
      Packet.circle j g (staticLabel β ρ e) = g (staticLabel β ρ e) := by
    simp only [Packet.circle,staticLabel_turn,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact inv_mul_cancel_left₀ Real.two_pi_pos.ne' _
  rw [Packet.orbit,circ,circ,circ]

#print axioms staticLabel_injective
#print axioms staticLabel_nonzero
#print axioms staticLabel_square
#print axioms staticLabel_turn
#print axioms staticLabel_orbit
end ADM.Quantum.Osgood
