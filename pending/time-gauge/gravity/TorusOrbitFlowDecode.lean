import TorusOrbitFlowGate

/-! # Recovering arbitrary labels from the two physical coefficient arrays -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open TorusAtlas.Clip (Slots slots bound_hom bound_wave rawQ rawP encode qr sumLabel diffLabel
  sqLength pair single factor radial radial_ge identity_on)
open LatticeCharge (Site idx)
open LatticeAtlas (envelope envelope_pos)
open AntiWick.Infinite


def readCircular (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (q p : Slots) : Labels
  | .inl g => ⟨ρ.val * q.1 g / Real.sqrt 2,p.1 g / (Real.sqrt 2 * ρ.val)⟩
  | .inr (i,b) =>
    let x (k : Fin 2) := envelope (idx i 0) * β.width i * q.2 i k
    let y (k : Fin 2) := envelope (idx i 0) * p.2 i k / β.width i
    if b then ⟨(x 0 - y 1)/2,(y 0 + x 1)/2⟩ else ⟨(x 0 + y 1)/2,(y 0 - x 1)/2⟩

theorem readCircular_raw (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (z : Labels) :
    readCircular β ρ (rawQ β ρ 1 z) (rawP β ρ 1 z) = z := by
  have hρ := ρ.property
  have h₂ : 0 < Real.sqrt 2 := by positivity
  funext j
  rcases j with g|⟨i,b⟩
  · apply Complex.ext <;> simp only [readCircular,rawQ,rawP] <;> field_simp
  have hi := β.pos i
  have he := envelope_pos (idx i 0)
  cases b <;> apply Complex.ext <;> simp [readCircular,rawQ,rawP,sumLabel,diffLabel] <;>
    field_simp <;> ring

theorem readCircular_sub (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (x y z w : Slots) :
    readCircular β ρ (x-y) (z-w) = readCircular β ρ x z - readCircular β ρ y w := by
  funext j
  rcases j with g|⟨i,(_|_)⟩ <;> apply Complex.ext <;> simp [readCircular] <;> ring

theorem readCircular_slots (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (x p : Coord) :
    readCircular β ρ (slots x) (slots p) = Packet.Chart.canonical β ρ x p := by
  simpa only [Packet.Chart.rawQ_canonical, Packet.Chart.rawP_canonical] using
    readCircular_raw β ρ (Packet.Chart.canonical β ρ x p)

theorem complex_cont {E : Type*} [TopologicalSpace E] {f : E → ℂ}
    (h : Continuous (fun x => (f x).re)) (k : Continuous (fun x => (f x).im)) :
    Continuous f := by
  have e := (Complex.continuous_ofReal.comp h).add
    ((Complex.continuous_ofReal.comp k).mul (continuous_const (y:=Complex.I)))
  simpa only [Function.comp_def,Complex.re_add_im] using e

theorem readCircular_continuous (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Continuous (fun p : Slots × Slots => readCircular β ρ p.1 p.2) := by
  refine continuous_pi fun j => ?_
  rcases j with g|⟨i,(_|_)⟩ <;> apply complex_cont <;> simp only [readCircular,
    Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem slots_continuous : Continuous slots := by
  refine continuous_fst.prodMk (continuous_pi fun i => continuous_pi fun k => ?_)
  exact (BoundedContinuousFunction.evalCLM ℝ (idx i k)).continuous.comp continuous_snd

theorem canonical_continuous (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Continuous (fun p : Coord × Coord => Packet.Chart.canonical β ρ p.1 p.2) := by
  rw [show (fun p : Coord × Coord => Packet.Chart.canonical β ρ p.1 p.2) =
    (fun p => readCircular β ρ (slots p.1) (slots p.2)) from
      funext fun _ => (readCircular_slots β ρ _ _).symm]
  exact (readCircular_continuous β ρ).comp
    ((slots_continuous.comp continuous_fst).prodMk (slots_continuous.comp continuous_snd))

#print axioms readCircular_raw
#print axioms canonical_continuous
end ADM.Quantum.Osgood
