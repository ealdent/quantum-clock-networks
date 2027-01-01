import TorusShearUniformCompact

/-! # The signed parity fringe as a local clock on a family of exact metrics -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
open Readout (pointer)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {s c a T ε p h t d δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {Γ : ℝ → ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {E : Fock.Lift.Scheme} {J : Reserve E} {R : ℕ} {w : Window u a}
  {K : Set Fock.Space} {M : ℕ → Marks}

namespace Counter
open TorusAtlas.Homogeneous (field field_smooth reading_exact initialSpeed)

/-- Four times the ideal displacement from one half, with sign reversed. -/
def dial (u : Atlas s c) (a : ℝ) (j : Fin 5) (Γ : ℝ → ℝ → TorusAtlas.State) (p t : ℝ) :=
  Real.sin (Real.sin (pointer u a (Γ p) j t) - Real.sin (pointer u a (Γ (-p)) j t))

private def pos (a : ℝ) (j : Fin 5) (y : TorusAtlas.State) := a⁻¹ * y.2.1.1 j

private def rate (u : Atlas s c) (a : ℝ) (j : Fin 5)
    (Γ : ℝ → ℝ → TorusAtlas.State) (p t : ℝ) :=
  Real.cos (Real.sin (pos a j (Γ p t)) - Real.sin (pos a j (Γ (-p) t))) *
    (Real.cos (pos a j (Γ p t)) * pos a j (field u (Γ p t)) -
     Real.cos (pos a j (Γ (-p) t)) * pos a j (field u (Γ (-p) t)))

variable (f : Fan u a j d T ε Γ)

include f in
theorem Fan.dial_zero (hp : |p| ≤ d) : dial u a j Γ p 0 = 0 := by
  simp only [dial,(f.rays p hp).zero,(f.rays (-p) (by rwa [abs_neg])).zero,sub_self,
    Real.sin_zero]

include f in
private theorem Fan.dial_deriv (hp : |p| ≤ d) (ht : |t| ≤ T) :
    HasDerivAt (dial u a j Γ p) (rate u a j Γ p t) t := by
  have h (q : ℝ) (hq : |q| ≤ d) :
      pointer u a (Γ q) j t = pos a j (Γ q t) ∧
      HasDerivAt (pointer u a (Γ q) j) (pos a j (field u (Γ q t))) t := by
    have r := (f.rays q hq).segment
    have hi := r.in_time ht
    constructor
    · rw [pointer,TorusAtlas.Homogeneous.signal,reading_exact (r.solution.inside t hi)]
      rfl
    · rw [pos,((r.solution.rate hi).shear j).1]
      exact (r.solution.signal_deriv j hi).const_mul _
  obtain ⟨h₁,hd₁⟩ := h p hp
  obtain ⟨h₂,hd₂⟩ := h (-p) (by rwa [abs_neg])
  have he := (hd₁.sin.sub hd₂.sin).sin
  simp only [Pi.sub_apply,h₁,h₂] at he
  exact he

include f in
private theorem Fan.rate_origin (hp : |p| ≤ d) :
    |rate u a j Γ p 0| / 2 = rise u a j p := by
  have A := f.rays p hp
  have B := f.rays (-p) (by rwa [abs_neg])
  have he := (A.derivative.sin.sub B.derivative.sin).sin
  simp only [Pi.sub_apply,A.zero,B.zero,Real.cos_zero,Real.sin_zero,sub_self,one_mul] at he
  rw [(f.dial_deriv hp (by simpa using A.duration.le)).unique he]
  rfl

include f in
private theorem Fan.rate_cont (hp : |p| ≤ d) :
    ContinuousAt (fun z : ℝ × ℝ => rate u a j Γ z.2 z.1) (0,p) := by
  have hv : Continuous (pos a j) := by unfold pos;fun_prop
  have A := f.rays p hp
  have B := f.rays (-p) (by rwa [abs_neg])
  have ht : |(0:ℝ)| ≤ T := by simpa using A.duration.le
  have h₁ : ContinuousAt (fun z : ℝ × ℝ => Γ z.2 z.1) (0,p) :=
    (f.continuous p 0 hp ht).comp (x:=(0,p)) (f:=fun z : ℝ × ℝ => (z.2,z.1))
      (continuous_snd.prodMk continuous_fst).continuousAt
  have h₂ : ContinuousAt (fun z : ℝ × ℝ => Γ (-z.2) z.1) (0,p) :=
    (f.continuous (-p) 0 (by rwa [abs_neg]) ht).comp (x:=(0,p)) (f:=fun z : ℝ × ℝ => (-z.2,z.1))
      (continuous_snd.neg.prodMk continuous_fst).continuousAt
  have h₃ := (field_smooth (A.segment.solution.inside 0 A.segment.solution.start)).continuousAt.comp
    (x:=(0,p)) (f:=fun z : ℝ × ℝ => Γ z.2 z.1) h₁
  have h₄ := (field_smooth (B.segment.solution.inside 0 B.segment.solution.start)).continuousAt.comp
    (x:=(0,p)) (f:=fun z : ℝ × ℝ => Γ (-z.2) z.1) h₂
  have x := hv.continuousAt.comp h₁
  have y := hv.continuousAt.comp h₂
  have hc := Real.continuous_cos
  have hs := Real.continuous_sin
  exact (hc.continuousAt.comp ((hs.continuousAt.comp x).sub (hs.continuousAt.comp y))).mul
    (((hc.continuousAt.comp x).mul (hv.continuousAt.comp h₃)).sub
      ((hc.continuousAt.comp y).mul (hv.continuousAt.comp h₄)))

theorem dial_le (u : Atlas s c) (a : ℝ) (j : Fin 5) (Γ : ℝ → ℝ → TorusAtlas.State) (p t : ℝ) :
    |dial u a j Γ p t| ≤ |pointer u a (Γ p) j t - pointer u a (Γ (-p)) j t| := by
  have hs (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x-y| := by
    rw [Real.sin_sub_sin,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
    have hh : |Real.sin ((x-y)/2)| ≤ |(x-y)/2| := Real.abs_sin_le_abs
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
    linarith only [hh]
  exact Real.abs_sin_le_abs.trans (hs _ _)


/-- The same lower bound works for the raw pointer gap and for clock
resolution by the coherent parity fringe. There is no zero-kick promise. -/
structure Band (u : Atlas s c) (a : ℝ) (j : Fin 5) (b d T ε m : ℝ)
    (Γ : ℝ → ℝ → TorusAtlas.State) : Prop extends Fan u a j d T ε Γ where
  inner : 0 < b
  width : b < d
  speed : 0 < m
  lower : ∀ p, b ≤ |p| → |p| ≤ d → m ≤ rise u a j p
  attained : ∃ p, b ≤ |p| ∧ |p| ≤ d ∧ rise u a j p = m
  ticks : ∀ p, b ≤ |p| → |p| ≤ d → ∀ x y, |x| ≤ T → |y| ≤ T →
    |dial u a j Γ p x - dial u a j Γ p y| ∈ Icc (rise u a j p * |x-y|) (3*rise u a j p*|x-y|)

private theorem ticks_of_deriv {F V : ℝ → ℝ} {m : ℝ}
    (hv : ∀ t, |t| ≤ T → HasDerivAt F (V t) t)
    (hm : ∀ t, |t| ≤ T → |V t| ∈ Icc m (3*m)) (x y : ℝ) (hx : |x| ≤ T) (hy : |y| ≤ T) :
    |F x - F y| ∈ Icc (m*|x-y|) (3*m*|x-y|) := by
  have hxy (z w : ℝ) (hz : |z| ≤ T) (hw : |w| ≤ T) (he : z < w) :
      |F w - F z| ∈ Icc (m*|w-z|) (3*m*|w-z|) := by
    have hI : Icc z w ⊆ Icc (-T) T := Icc_subset_Icc (abs_le.mp hz).1 (abs_le.mp hw).2
    have H : ∀ r ∈ Icc z w, HasDerivAt F (V r) r := fun r hr => hv _ (abs_le.mpr (hI hr))
    obtain ⟨v,hv',hV⟩ := exists_hasDerivAt_eq_slope F V he
      (fun r hr => (H r hr).continuousAt.continuousWithinAt)
      (fun r hr => H r (Ioo_subset_Icc_self hr))
    have h := hm v (abs_le.mpr (hI (Ioo_subset_Icc_self hv')))
    rw [hV,abs_div] at h
    have hpos := abs_pos.mpr (sub_ne_zero.mpr he.ne')
    exact ⟨(le_div_iff₀ hpos).mp h.1,(div_le_iff₀ hpos).mp h.2⟩
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm (F x)]
    exact hxy x y hx hy h
  · simp [h]
  · exact hxy y x hy hx h

include f in
theorem Fan.band {b : ℝ} (hb : 0 < b) (hd : b < d) :
    ∃ τ m, Band u a j b d τ ε m Γ := by
  let S : Set ℝ := Icc (-d) d ∩ {p : ℝ | b ≤ |p|}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_id.abs)
  have hne : S.Nonempty := ⟨b,abs_le.mp ((abs_of_pos hb).le.trans hd.le),(abs_of_pos hb).ge⟩
  have hv (p : ℝ) (hp : p ∈ S) :
      ContinuousAt (fun r => |rate u a j Γ r 0|/2) p :=
    ((f.rate_cont (abs_le.mpr hp.1)).comp (f:=fun r => ((0:ℝ),r))
      (continuous_const.prodMk continuous_id).continuousAt).abs.div_const _
  have hr (p : ℝ) (hp : p ∈ S) : 0 < |rate u a j Γ p 0|/2 := by
    rw [f.rate_origin (abs_le.mpr hp.1)]
    exact f.distinct p (abs_pos.mp (hb.trans_le hp.2)) (abs_le.mpr hp.1)
  obtain ⟨q,hq,hmin⟩ := hS.exists_isMinOn hne
    (f:=fun p => |rate u a j Γ p 0|/2) (fun p hp => (hv p hp).continuousWithinAt)
  have hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ S,
      |rate u a j Γ p t| ∈ Ioo (|rate u a j Γ p 0|/2) (3*(|rate u a j Γ p 0|/2)) := by
    apply hS.eventually_forall_of_forall_eventually
    intro p hp
    have h₁ := (hv p hp).comp (f:=Prod.snd) (x:=((0:ℝ),p)) continuous_snd.continuousAt
    have h₂ := (f.rate_cont (abs_le.mpr hp.1)).abs
    have h₃ := (continuousAt_const (y:=(3:ℝ))).mul h₁
    have hl : |rate u a j Γ p 0|/2 < |rate u a j Γ p 0| := by linarith only [hr p hp]
    have hh : |rate u a j Γ p 0| < 3*(|rate u a j Γ p 0|/2) := by linarith only [hr p hp]
    exact (h₁.eventually_lt h₂ hl).and (h₂.eventually_lt h₃ hh)
  obtain ⟨r,hr₀,hsub⟩ := Metric.mem_nhds_iff.mp hu
  let τ := min T (r/2)
  have hτ : 0 < τ := lt_min (f.rays q (abs_le.mpr hq.1)).duration (half_pos hr₀)
  have hT : τ ≤ T := min_le_left _ _
  have f' : Fan u a j d τ ε Γ :=
    ⟨f.radius,fun p hp => (f.rays p hp).shorten hτ hT,
      fun p t hp ht => f.continuous p t hp (ht.trans hT),f.distinct⟩
  refine ⟨τ,_,f',hb,hd,hr q hq,?_,⟨q,hq.2,abs_le.mpr hq.1,(f.rate_origin (abs_le.mpr hq.1)).symm⟩,?_⟩
  · intro p hp hp'
    rw [← f.rate_origin hp']
    exact hmin (show p ∈ S from ⟨abs_le.mp hp',hp⟩)
  intro p hp hp'
  apply ticks_of_deriv (fun t ht => f.dial_deriv hp' (ht.trans hT))
  intro t ht
  have h : t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (ht.trans (min_le_right _ _)).trans_lt (half_lt_self hr₀)
  rw [← f.rate_origin hp']
  exact Ioo_subset_Icc_self (hsub h p ⟨abs_le.mp hp',hp⟩)

theorem Band.mirrored {b m : ℝ} (r : Band u a j b d T ε m Γ) (hl : b ≤ |p|) (hp : |p| ≤ d) :
    Mirrored u a j p T ε ε (Γ p) (Γ (-p)) := by
  have A := r.rays p hp
  refine ⟨A,r.rays (-p) (by rwa [abs_neg]),r.speed.trans_le (r.lower p hl hp),?_⟩
  intro t ht
  have hh := r.ticks p hl hp t 0 ht (by simpa using A.duration.le)
  rw [r.toFan.dial_zero hp,sub_zero,sub_zero] at hh
  exact hh.1.trans (dial_le _ _ _ _ _ _)

#print axioms Fan.band
#print axioms Band.mirrored

#print axioms Fan.dial_zero
#print axioms dial_le
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
