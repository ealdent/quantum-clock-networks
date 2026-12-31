import TorusQuadraticLocal
import TorusQuadraticNet

/-! # Uniform local convergence for a strongly continuous detector family -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c a C ε : ℝ} {u : Atlas s c} {A : Finset Site} {K : Set ↥neutral}

theorem compact_reading (a : ℝ) : CompactSpace (Reading a) := by
  refine isCompact_iff_compactSpace.mp ?_
  have h : {t : ℝ | |t| ≤ a} = Icc (-a) a := Set.ext fun t => by change |t| ≤ a ↔ -a ≤ t ∧ t ≤ a; exact abs_le
  exact (congrArg IsCompact h).mpr isCompact_Icc

theorem continuous_apply {T : Type} [TopologicalSpace T] {P : T → End}
    (hb : ∀ t, ‖P t‖ ≤ C) (hc : ∀ x : ↥neutral, Continuous (fun t => P t x))
    {Y : Type} [TopologicalSpace Y] {g : Y → T} {f : Y → ↥neutral}
    (hg : Continuous g) (hf : Continuous f) :
    Continuous (fun y => P (g y) (f y)) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hv := (((hc (f y)).comp hg).tendsto y)
  refine hv.congr_dist ?_
  have hl : Tendsto (fun z => C * dist (f y) (f z)) (𝓝 y) (𝓝 0) := by
    simpa only [dist_self,mul_zero] using
      ((tendsto_const_nhds (x:=f y)).dist (hf.tendsto y)).const_mul C
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) hl
  simp only [Function.comp_apply,dist_eq_norm,← map_sub]
  exact (P (g z)).le_of_opNorm_le (hb _) _

theorem continuous_transport (s c : ℝ) (A : Finset Site) {T : Type} [TopologicalSpace T]
    {P : T → End} (hb : ∀ t, ‖P t‖ ≤ C)
    (hc : ∀ x : ↥neutral, Continuous (fun t => P t x))
    {Y : Type} [TopologicalSpace Y] {g : Y → T} {q : Y → ℝ} {f : Y → ↥neutral}
    (hg : Continuous g) (hq : Continuous q) (hf : Continuous f) :
    Continuous (fun y => transport s c A 0 (q y) (P (g y)) (f y)) :=
  continuous_motion s c A hq continuous_const (continuous_apply hb hc hg
    (continuous_motion s c A continuous_const hq hf))

variable (ρ : TorusQuantum.Width) (w : Window u a)

/-- The calibration parameter can vary independently of the interrogation
time. Only strong continuity of the operations and a common norm bound
are required. -/
theorem family_limit {T : Type} [TopologicalSpace T] [CompactSpace T] {P : T → End}
    (hp : ∀ z, Supported A (P z)) (hb : ∀ z, ‖P z‖ ≤ C)
    (hc : ∀ x : ↥neutral, Continuous (fun z => P z x))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t, |t| ≤ a → ∀ z,
      ‖pull (clockU (atPlanck β h) ρ w) (P z) t t x -
        transport s c A 0 t (P z) x‖ < ε := by
  let η := ε / (|C| + 1)
  have hη : 0 < η := by unfold η; positivity
  let K' := (fun p : T × ℝ × ↥neutral => transport s c A 0 p.2.1 (P p.1) p.2.2) ''
    (univ ×ˢ Icc (-a) a ×ˢ K)
  have hu : IsCompact K' := (isCompact_univ.prod (isCompact_Icc.prod hK)).image
    (continuous_transport s c A hb hc continuous_fst continuous_snd.fst continuous_snd.snd)
  filter_upwards [hybrid_compact ρ w A hK hη,hybrid_compact ρ w A hu hη]
    with h h1 h2 β hm x hx t ht z
  let y := transport s c A 0 t (P z) x
  have hy : y ∈ K' := ⟨(z,t,x),⟨mem_univ _,abs_le.mp ht,hx⟩,rfl⟩
  have ht' := strong_transfer ρ w A (hp z) (atPlanck β h) x y t
  rw [← transport_pull,show transport s c A 0 t (P z) x = y from rfl,
    sub_self,norm_zero,zero_add] at ht'
  have h₁ := (mul_le_mul_of_nonneg_left (h1 β hm x hx t ht).le
    (norm_nonneg (P z))).trans (mul_le_mul_of_nonneg_right
      ((hb z).trans (le_abs_self _)) hη.le)
  refine ht'.trans_lt ((add_lt_add_of_le_of_lt h₁ (h2 β hm y hy t ht)).trans_eq ?_)
  rw [← add_one_mul]
  exact mul_div_cancel₀ ε (by positivity : |C| + 1 ≠ 0)

theorem reading_continuous {P : ℝ → End}
    (hc : ∀ x : ↥neutral, ContinuousOn (fun t => P t x) (Icc (-a) a)) (x : ↥neutral) :
    Continuous (fun t : Reading a => P t.val x) :=
  (hc x).comp_continuous continuous_subtype_val (fun t => abs_le.mp t.property)

/-- Time-dependent calibration, with one fixed finite support for the path. -/
theorem variable_limit {P : ℝ → End}
    (hp : ∀ t, |t| ≤ a → Supported A (P t)) (hb : ∀ t, |t| ≤ a → ‖P t‖ ≤ C)
    (hc : ∀ x : ↥neutral, ContinuousOn (fun t => P t x) (Icc (-a) a))
    (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t, |t| ≤ a →
      ‖pull (clockU (atPlanck β h) ρ w) (P t) t t x -
        transport s c A 0 t (P t) x‖ < ε := by
  letI := compact_reading a
  filter_upwards [family_limit ρ w (P:=fun r : Reading a => P r.val)
    (fun r => hp _ r.property) (fun r => hb _ r.property) (reading_continuous hc) hK he]
    with h hh β hm x hx t ht
  exact hh β hm x hx t ht ⟨t,ht⟩

#print axioms continuous_apply
#print axioms family_limit
#print axioms variable_limit

end ADM.Quantum.Osgood.Quadratic.Sequence
