import TorusChoiceRead

/-! # A common interval of distinguishability at finite and infinite cutoff -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Choice
open TorusSpace Wheeler Filter Set MeasureTheory
open LatticeCharge (Site)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit vacuum vacuum_unit End)
open scoped Topology ContDiff Real InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open TorusRead (Ramp window)

variable (i : Fin 5)

def difference (i : Fin 5) (A B : Path ↥neutral) (κ r : ℝ) (t : ℝ) :=
  reading i B κ r t - reading i A κ r t

private theorem diff_deriv (A B : Path ↥neutral) (κ r t : ℝ) :
    HasDerivAt (difference i A B κ r)
      (deriv (reading i B κ r) t - deriv (reading i A κ r) t) t :=
  ((TorusRead.read_derivative B κ r t (low i true) (launch i)).differentiableAt.hasDerivAt).sub
    (TorusRead.read_derivative A κ r t _ _).differentiableAt.hasDerivAt

private theorem diff_cont (A B : Path ↥neutral) (κ r : ℝ) :
    Continuous (deriv (difference i A B κ r)) := by
  rw [show deriv (difference i A B κ r) = fun t =>
    deriv (reading i B κ r) t - deriv (reading i A κ r) t from
      funext fun t => (diff_deriv i A B κ r t).deriv]
  exact (TorusRead.deriv_continuous B κ r _ _).sub (TorusRead.deriv_continuous A κ r _ _)

variable (ha : Window u a)

def gap (ha : Window u a) (i : Fin 5) (r : ℝ) :=
  difference i (continuum b ρ ha) (alternative b ρ ha i) (rate b c) r

def sectionGap (ha : Window u a) (i : Fin 5) (r : ℝ) (S : Finset Site) :=
  difference i (cylinder b ρ ha S) (sections b ρ ha i S) (rate b c) r

theorem common_window (hc : c ≠ 0) (r : ℝ) :
    ∃ δ > 0, Ramp (gap b ρ ha i r) r δ (slopeGap b ρ a i c) ∧
      ∀ᶠ S in atTop, Ramp (sectionGap b ρ ha i r S) r δ (slopeGap b ρ a i c) := by
  let v := slopeGap b ρ a i c
  have hn : v ≠ 0 := gap_ne b ρ i ha.pos hc
  have hr : r ∈ Ioo (r-1) (r+1) := ⟨sub_lt_self _ zero_lt_one,lt_add_one _⟩
  have hv : deriv (gap b ρ ha i r) r = v := (gap_deriv b ρ i (continuum b ρ ha) a c r).deriv
  have hA := TorusRead.derivative_limit (continuum b ρ ha) (rate b c) (low i true)
    (launch i) (cylinder b ρ ha) (l:=atTop) hr (fun ε hε =>
      (energy_limit ha ε hε).mono fun _ hS t _ => hS b ρ t)
  have hB := TorusRead.derivative_limit (alternative b ρ ha i) (rate b c) (low i true)
    (launch i) (sections b ρ ha i) (l:=atTop) hr (fun ε hε =>
      (generator_limit ha i ε hε).mono fun _ hS t _ => hS b ρ t)
  have hm : Tendsto (fun p : Finset Site × ℝ => deriv (sectionGap b ρ ha i r p.1) p.2)
      (atTop ×ˢ 𝓝 r) (𝓝 v) := by
    rw [← hv]
    simp only [sectionGap,gap,(diff_deriv _ _ _ _ _ _).deriv]
    exact hB.sub hA
  have h0 : Tendsto (deriv (gap b ρ ha i r)) (𝓝 r) (𝓝 v) := by
    rw [← hv]
    exact (diff_cont i (continuum b ρ ha) (alternative b ρ ha i) (rate b c) r).tendsto r
  have close : ∀ᶠ w in 𝓝 v, |w-v| < |v|/2 := Metric.ball_mem_nhds _ (half_pos (abs_pos.mpr hn))
  obtain ⟨Q,hQ,T,hT,hQT⟩ := eventually_prod_iff.mp (hm.eventually close)
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((h0.eventually close).and hT)
  rw [Real.closedBall_eq_Icc] at hs
  refine ⟨δ,hδ,⟨hδ,hn,fun t => (diff_deriv i (continuum b ρ ha) (alternative b ρ ha i) (rate b c) r t).differentiableAt,
    fun _ hu => (hs hu).1⟩,?_⟩
  filter_upwards [hQ] with S hS
  exact ⟨hδ,hn,fun t => (diff_deriv i (cylinder b ρ ha S) (sections b ρ ha i S) (rate b c) r t).differentiableAt,fun _ hu => hQT hS (hs hu).2⟩

theorem common_separation (hc : c ≠ 0) (r : ℝ) :
    ∃ δ > 0, (∀ t ∈ window r δ,
      |slopeGap b ρ a i c|/2 * |t-r| ≤ |gap b ρ ha i r t|) ∧
      ∀ᶠ S in atTop, ∀ t ∈ window r δ,
        |slopeGap b ρ a i c|/2 * |t-r| ≤ |sectionGap b ρ ha i r S t| := by
  obtain ⟨δ,hδ,h,hS⟩ := common_window b ρ i ha hc r
  have step (f : ℝ → ℝ) (hr : Ramp f r δ (slopeGap b ρ a i c)) (hf : f r = 0)
      (t : ℝ) (ht : t ∈ window r δ) : |slopeGap b ρ a i c|/2 * |t-r| ≤ |f t| := by
    simpa only [hf,sub_zero] using hr.separation t ht r hr.center
  refine ⟨δ,hδ,step _ h ?_,?_⟩
  · rw [gap,difference,reading_initial,reading_initial,sub_self]
  filter_upwards [hS] with S hJ
  refine step _ hJ ?_
  rw [sectionGap,difference,reading_initial,reading_initial,sub_self]

#print axioms common_window
#print axioms common_separation

end ADM.Quantum.TorusAtlas.Clip.Choice
