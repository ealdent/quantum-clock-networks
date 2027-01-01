import TorusOsgoodRemoval

/-! # Passing between physical complex amplitudes and raw standard Gaussian coordinates -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

open TorusAtlas (weaken cutoff includeFinite)
open TorusAtlas.Clip (data restrict projection compactSet)
open TorusQuantum (modeIn decode)
variable {frame β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {R S : Finset Site}

variable {ι : Type}

def Probe.dilate (F : Probe ι) (d : ℝ) : Probe ι where
  value z := F.value (d • z)
  cap := F.cap
  bounded z := F.bounded (d • z)
  measurable := F.measurable.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply (X:=fun _ : ι => ℂ) i).const_smul d)

def Detector.dilate (F : Detector) (d : ℝ) : Detector where
  toProbe := F.toProbe.dilate d
  invariant i t z := by
    change F.value (d • AntiWick.turn (AntiWick.Infinite.component i) t z) = F.value (d • z)
    rw [show d • AntiWick.turn (AntiWick.Infinite.component i) t z =
      AntiWick.turn (AntiWick.Infinite.component i) t (d • z) from
      funext fun j => (mul_smul_comm d (Bargmann.phase (AntiWick.Infinite.component i) t j) (z j)).symm]
    exact F.invariant _ _ _

theorem Detector.Lifts.dilate {F : Probe ι} {e : ι ↪ AllMode}
    (h : A₀.Lifts e F) (d : ℝ) : (A₀.dilate d).Lifts e (F.dilate d) := fun z => h (d • z)

theorem TimeContinuous.dilate {F : ℝ → Detector} (h : TimeContinuous F) (d : ℝ) :
    TimeContinuous (fun t => (F t).dilate d) := by
  intro t ε he
  filter_upwards [h t ε he] with r hr z
  exact hr (d • z)

variable [Fintype ι] {F : Probe ι} {D d : ℝ}

theorem profile_cap (h : JetCap univ F.env.val D 1) (hd : 0 ≤ d) :
    JetCap univ (F.dilate d).env.val (D*1+D*1*1) d := h.comp (JetCap.dilate _ hd)

theorem BddTwo.dilate (h : BddTwo F) (hd : 0 ≤ d) : BddTwo (F.dilate d) :=
  (profile_cap h.cap.choose_spec hd).probe

variable [DecidableEq ι]

theorem profile_cost (h : JetCap univ F.env.val D 1) (hd : 0 ≤ d) (z : ι → ℂ) :
    secondCost Finset.univ (h.probe.dilate hd).symbol z ≤
      (d^2)^2 * jetRate ι (D*1+D*1*1) ^ 2 := by
  have he : put (Function.Embedding.refl ι) z = id :=
    funext fun x => funext fun i => put_image _ _ _ i
  have hq := JetCap.cost (a:=D*1+D*1*1) (d:=d) (Function.Embedding.refl ι) (h.probe.dilate hd).symbol z
  rw [he,Function.comp_id,Finset.map_refl] at hq
  exact hq (profile_cap h hd)

theorem fderiv_units {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {g : E → H}
    (h : Differentiable ℝ g) (d : ℝ) (z : E) :
    fderiv ℝ (fun y => g (d • y)) z = d • fderiv ℝ g (d • z) := by
  let A := d • ContinuousLinearMap.id ℝ E
  change fderiv ℝ (g ∘ A) z = _
  rw [fderiv_comp _ (h _) A.differentiableAt,A.fderiv]
  apply ContinuousLinearMap.ext
  intro x
  exact (fderiv ℝ g (d • z)).map_smul d x

theorem grad_units (hf : BddTwo F) (hd : 0 ≤ d) (i : ι) (z : ι → ℂ) :
    ((hf.dilate hd).symbol.grad i).val z =
      (d:ℂ) * (hf.symbol.grad i).val (d • z) := by
  change selector i (fderiv ℝ (fun y => F.env.val (d • y)) z) =
    (d:ℂ) * selector i (fderiv ℝ F.env.val (d • z))
  rw [fderiv_units hf.one.diff,map_smul,Complex.real_smul]

#print axioms profile_cost
#print axioms grad_units
end ADM.Quantum.Osgood
