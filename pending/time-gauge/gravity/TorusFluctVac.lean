import TorusFluctVacSum

/-! # Vacuum fluctuations of the full clipped de Sitter energy -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open MeasureTheory
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (coefficient envelope envelope_pos site)
open TorusAtlas (Atlas weaken weakCoord)
open TorusAtlas.Clip (Window Slots rawQ rawP data)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {s c a : ℝ} {u : Atlas s c}

/-- The wave constant occurs twice for position (mass and stiffness) and
once for momentum. Only the five shear coordinates depend on ρ. -/
def vacuumConstant (s a : ℝ) (ρ : TorusQuantum.Width) :=
  (5 * (Real.sqrt 2 / ρ.val) ^ 2 + waveConstant a) + waveConstant a +
    inertia s * (5 * (Real.sqrt 2 * ρ.val) ^ 2 + waveConstant a)

theorem vacuumConstant_nonneg (s : ℝ) (ha : 0 < a) (ρ : TorusQuantum.Width) :
    0 ≤ vacuumConstant s a ρ := by
  have hi := inertia_pos s
  have hw := waveConstant_nonneg ha
  unfold vacuumConstant
  positivity

/-- Both the integrability and the rate hold for the infinite-mode symbol. -/
theorem vacuum_rate (s : ℝ) (ha : 0 < a) (frame : ScaleTT.Frame)
    (hw : ∀ i, frame.width i = 1) (ρ : TorusQuantum.Width) {m : ℝ}
    (hm : 0 < m) (hm' : m ≤ 1) :
    Integrable (fun z : Labels => vacuumEnergy (weaken (data frame ρ ha m s z))) (law AllMode) ∧
      (∫ z : Labels, vacuumEnergy (weaken (data frame ρ ha m s z)) ∂law AllMode) ≤
        vacuumConstant s a ρ * m ^ ((9:ℝ)/5) := by
  obtain ⟨hq,bq⟩ := (inputQ frame hw ρ m).mass ha hm hm'
  obtain ⟨hk,bk⟩ := (inputQ frame hw ρ m).stiff ha hm
  obtain ⟨hp,bp⟩ := (inputP frame hw ρ m).mass ha hm hm'
  simp only [vacuumEnergy_eval,data]
  refine ⟨(hq.add hk).add (hp.const_mul _),?_⟩
  rw [integral_add (hq.add'' hk) (hp.const_mul (inertia s)),integral_add hq hk,integral_const_mul,
    vacuumConstant,add_mul,add_mul,mul_assoc (inertia s)]
  exact add_le_add (add_le_add bq bk) (mul_le_mul_of_nonneg_left bp (inertia_pos _).le)

/-- Uniform bound at every positive label scale up to one, for arbitrary
positive shear width and unit wave widths. -/
theorem vacuum_size (w : Window u a) (frame : ScaleTT.Frame)
    (hw : ∀ i, frame.width i = 1) (ρ : TorusQuantum.Width) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℝ, 0 < m → m ≤ 1 →
      (∫ z : Labels, vacuumEnergy (weaken (data frame ρ w.pos m s z)) ∂law AllMode) ≤
        C * m ^ (9/5:ℝ) :=
  ⟨vacuumConstant s a ρ,vacuumConstant_nonneg s w.pos ρ,
    fun _ hm hm' => (vacuum_rate s w.pos frame hw ρ hm hm').2⟩

#print axioms vacuumConstant_nonneg
#print axioms vacuum_rate
#print axioms vacuum_size
end ADM.Quantum.Osgood.Noise
