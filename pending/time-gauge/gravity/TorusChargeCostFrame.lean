import TorusChargeCostChart

/-! # Exact cost of a chart's canonical label -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}

open TorusAtlas (Coord Atlas Ball)
open Chart (canonical)
open LatticeCharge (idx)
open LatticeAtlas (coefficient)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

def siteCost (α : Labels) (i : Site) :=
  (‖α (.inr (i,false))‖^2 + ‖α (.inr (i,true))‖^2) * wave i

theorem site_sum (hs : Summable (siteCost α)) :
    HasSum (fun i => ‖α i‖^2 * freq i) (∑' i, siteCost α i) := by
  let f := fun i => ‖α i‖^2 * freq i
  have h1 : Summable (f ∘ Sum.inl) := (hasSum_fintype _).summable
  have h2 : Summable (f ∘ Sum.inr) := by
    rw [summable_prod_of_nonneg (f:=f ∘ Sum.inr) (fun _ => mul_nonneg (sq_nonneg _) (freq_nonneg _))]
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [Function.comp_def,tsum_bool,f,freq_wave,← add_mul] using hs
  have he : ∑' i, f i = ∑' i, siteCost α i := by
    rw [Summable.tsum_sum h1 h2]
    change _ + ∑' i, (f ∘ Sum.inr) i = _
    rw [h2.tsum_prod]
    simp [f,tsum_bool,siteCost,add_mul]
  exact he ▸ (Summable.sum f h1 h2).hasSum

/-- Sum of the actual cosine and sine Fourier coefficients squared. -/
def amplitudes (x : Coord) (i : Site) :=
  (coefficient x.2 (idx i 0))^2 + (coefficient x.2 (idx i 1))^2

theorem envelope_pair (i : Site) : LatticeAtlas.envelope (idx i 1) = LatticeAtlas.envelope (idx i 0) := by
  simp only [LatticeAtlas.envelope,LatticeAtlas.length,TensorForm.K,idx]

theorem site_formula (x p : Coord) (i : Site) :
    siteCost (canonical b ρ x p) i =
    wave i / 2 * (b.width i ^ 2 * amplitudes x i + (b.width i ^ 2)⁻¹ * amplitudes p i) := by
  rw [Chart.canonical_eq]
  simp only [siteCost,TorusAtlas.Clip.encode,Chart.unitFrame,TorusAtlas.Clip.qr,TorusAtlas.Clip.pi,
    one_mul,div_one,amplitudes,coefficient,envelope_pair,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  have hw := b.pos i
  field_simp
  ring

theorem amplitudes_le (x : Coord) (i : Site) :
    amplitudes x i ≤ LatticeAtlas.envelope (idx i 0)^2 * (2 * ‖x.2‖^2) := by
  have hn (k : Fin 2) : (x.2 (idx i k))^2 ≤ ‖x.2‖^2 := by
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _)
      (x.2.norm_coe_le_norm (idx i k)) 2
  simp only [amplitudes,coefficient,envelope_pair,mul_pow,← mul_add,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hn 0) (hn 1)) (sq_nonneg _)

theorem weight_sum : Summable (fun i : Site => wave i^2 * LatticeAtlas.envelope (idx i 0)^2) := by
  have hi : Function.Injective (fun i : Site => idx i 0) := by
    intro i j h
    exact congrArg (fun p : TensorForm.Index => (p.1,p.2.1)) h
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (LatticeAtlas.budget_sum.comp_injective hi)
  intro i
  let k := idx i 0
  change TensorForm.K k ^ 2 * LatticeAtlas.envelope k ^ 2 ≤ LatticeAtlas.budget k
  have hl : 0 ≤ LatticeAtlas.length k := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hk := TensorForm.K_pos k
  unfold LatticeAtlas.budget LatticeAtlas.envelope
  rw [sq (Real.exp _),← Real.exp_add]
  exact mul_le_mul (by nlinarith [sq_nonneg (TensorForm.K k)])
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)

/-- Sufficient control for polynomially scaled quadratures, including
the instantaneous free oscillator widths. -/
def Controlled (b : ScaleTT.Frame) : Prop :=
  ∃ C > (0:ℝ), ∀ i, b.width i ^ 2 ≤ C * wave i ∧ (b.width i ^ 2)⁻¹ ≤ C * wave i

theorem controlled_sum (hb : Controlled b) (x p : Coord) :
    Summable (siteCost (canonical b ρ x p)) := by
  obtain ⟨C,hC,hw⟩ := hb
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (wave_pos i).le) ?_
    (weight_sum.mul_left (C * (‖x.2‖^2 + ‖p.2‖^2)))
  intro i
  rw [site_formula]
  have hk := wave_pos i
  have hx (z : Coord) : 0 ≤ amplitudes z i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (hw i).1 (amplitudes_le x i) (hx _) (by positivity))
    (mul_le_mul (hw i).2 (amplitudes_le p i) (hx _) (by positivity)))
    (show 0 ≤ wave i / 2 by positivity)) ?_
  exact le_of_eq (by ring)

theorem controlled_first (hb : Controlled b) (x p : Coord) :
    HasFirst (canonical b ρ x p) :=
  (site_sum (controlled_sum b ρ hb x p)).summable

#print axioms site_formula
#print axioms controlled_first

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
