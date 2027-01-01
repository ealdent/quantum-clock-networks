import TorusOrbitFlowShearRate

/-! # Exact small homogeneous displacements in the infinite clipped chart -/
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

open AntiWick.Infinite
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}

open TorusAtlas (State shearUnit)
open TorusAtlas.Clip (single single_le identity_on ProfileReduction)
open scoped ContDiff
variable {x p : ℝ → Coord} {g : Fin 5} {t r : ℝ}


open TorusAtlas.Clip (slots small_identity inner_slots unchanged slots_injective
  rawQ rawP data encode)
open AntiWick.Infinite.Packet.Chart (canonical)

def shearX (ρ : TorusQuantum.Width) : ℂ →L[ℝ] ℝ := (Real.sqrt 2 / ρ.val) • Complex.reCLM
def shearP (ρ : TorusQuantum.Width) : ℂ →L[ℝ] ℝ := (Real.sqrt 2 * ρ.val) • Complex.imCLM

theorem shearX_canonical (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (q m : Coord) (g : Fin 5) : shearX ρ (canonical β ρ q m (.inl g)) = q.1 g := by
  have h := congrArg (fun x : TorusAtlas.Clip.Slots => x.1 g)
    (Packet.Chart.rawQ_canonical β ρ q m)
  simpa only [shearX,ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.reCLM_apply,
    rawQ,mul_one,slots] using h

theorem shearP_canonical (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (q m : Coord) (g : Fin 5) : shearP ρ (canonical β ρ q m (.inl g)) = m.1 g := by
  have h := congrArg (fun x : TorusAtlas.Clip.Slots => x.1 g)
    (Packet.Chart.rawP_canonical β ρ q m)
  simpa only [shearP,ContinuousLinearMap.smul_apply,smul_eq_mul,Complex.imCLM_apply,
    rawP,mul_one,slots] using h

def displace (q : Coord) (g : Fin 5) (v l : ℝ) := q + l • (v • shearUnit g)

theorem displace_tail (q : Coord) (g : Fin 5) (v l : ℝ) : (displace q g v l).2 = q.2 := by
  simp [displace,shearUnit]

theorem displace_label (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (q m : Coord)
    (g : Fin 5) (v : ℂ) (l : ℝ) :
    canonical β ρ q m + l • axis (.inl g) v =
      canonical β ρ (displace q g (shearX ρ v) l) (displace m g (shearP ρ v) l) := by
  have hρ := ρ.property
  have h₂ : 0 < Real.sqrt 2 := by positivity
  rw [Packet.Chart.canonical_eq,Packet.Chart.canonical_eq]
  funext j
  rcases j with i|⟨i,b⟩
  · by_cases hi : i = g
    · subst i
      apply Complex.ext <;> simp [encode,axis,displace,shearUnit,shearX,shearP,
        Packet.Chart.unitFrame] <;> field_simp
    · simp [encode,axis,displace,shearUnit,hi]
  cases b <;> simp [encode,axis,TorusAtlas.Clip.qr,TorusAtlas.Clip.pi,
    displace_tail]

theorem displace_open (ha : 0 < a) {q : Coord} (hq : ‖q‖ ≤ a/4)
    (g : Fin 5) (v : ℝ) :
    ∀ᶠ l in 𝓝 (0:ℝ), TorusAtlas.Clip.bound ha (slots (displace q g v l)) =
      displace q g v l := by
  have hc : Continuous (fun l => ‖displace q g v l‖) := by unfold displace; fun_prop
  have h₀ : ‖displace q g v 0‖ < a/2 := by simp [displace]; linarith
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with l hl
  apply slots_injective
  apply unchanged
  constructor
  · intro i
    have he := (norm_le_pi_norm (displace q g v l).1 i).trans_lt ((norm_fst_le _).trans_lt hl)
    rw [Real.norm_eq_abs] at he
    change ((displace q g v l).1 i)^2 ≤ a^2/4
    have hh := pow_le_pow_left₀ (abs_nonneg _) he.le 2
    rw [sq_abs] at hh
    linarith
  · simpa only [slots,displace_tail] using (inner_slots hq).2

#print axioms displace_label
#print axioms displace_open
end ADM.Quantum.Osgood
