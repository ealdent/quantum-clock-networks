import SliceDirectBracket
import SlicePhysical

/-! One conull set simultaneously for all regular lapse, shift and surface tests. -/

noncomputable section
namespace ADM.Slice.Direct
open MeasureTheory TopologicalSpace Set
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {b : Bundle} {S : Finset X} {h : ℝ}

private def Coded {ι : Type} (Z : ℝ → ι → ℂ) : Prop :=
  ∃ (P : Type) (_ : TopologicalSpace P) (_ : SecondCountableTopology P)
    (p : ℝ → P) (g : ι → P → ℂ),
    (∀ i, Continuous (g i)) ∧ ∀ r i, Z r i = g i (p r)

/-- An arbitrary index family of zero tests uses one conull set whenever
their values are continuous functions of one second-countable parameter. -/
private theorem Coded.zero_ae {ι : Type} {Z : ℝ → ι → ℂ} (hc : Coded Z)
    (he : ∀ i, ∀ᵐ r ∂(volume : Measure ℝ), Z r i = 0) :
    ∀ᵐ r ∂(volume : Measure ℝ), ∀ i, Z r i = 0 := by
  obtain ⟨P,_,_,p,g,hg,e⟩ := hc
  let V (i : ι) := {u : P | g i u ≠ 0}
  have ho : ∀ i, IsOpen (V i) := fun i => isOpen_ne.preimage (hg i)
  obtain ⟨T,hT,hcover⟩ := isOpen_iUnion_countable V ho
  have he' : ∀ᵐ r ∂(volume : Measure ℝ), ∀ i ∈ T, Z r i = 0 :=
    (ae_ball_iff hT).mpr (fun i _ => he i)
  filter_upwards [he'] with r hr i
  by_contra hn
  have hu : p r ∈ ⋃ j, V j := mem_iUnion.mpr ⟨i,by rw [e] at hn; exact hn⟩
  rw [← hcover] at hu
  obtain ⟨j,hj,hneq⟩ := mem_iUnion₂.mp hu
  exact hneq ((e r j).symm.trans (hr _ hj))

private structure Probe (S : Finset X) where
  N : X → ℝ
  B : X → X
  hn : Regular S ℝ N
  hb : Regular S X B
  A : Surface

private def response (b : Bundle) (h : ℝ) (z : Sections b.patch S) (r : ℝ) (i : Probe S) : ℂ :=
  (field b h i.hn i.hb r (z r)).val i.A

private theorem response_coded (b : Bundle) (h : ℝ) (z : Sections b.patch S)
    (hz : z ∈ (bundleCore b S).D) : Coded (response b h z) := by
  change z ∈ Submodule.span ℂ (atoms b S) at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨T,ht,ψ,rfl⟩ := hz
    let F (i : Probe S) (r : ℝ) :=
      (-Complex.I * (h:ℂ)) • delta b.patch S (deform (b.F (b.p r)) i.N i.B) (T (b.p r)) i.A
    have hf (i : Probe S) : Continuous (F i) :=
      ((ht.delta i.hn i.hb).scale (-Complex.I * (h:ℂ))).continuous i.A
    refine ⟨ℝ × ℂ,inferInstance,inferInstance,fun r => (r,ψ r),fun i u => u.2 * F i u.1,
      fun i => continuous_snd.mul ((hf i).comp continuous_fst),?_⟩
    intro r i
    rw [response,Symbolic.tensor,map_smul]
    rfl
  | zero =>
    refine ⟨ℝ,inferInstance,inferInstance,id,fun _ _ => 0,fun _ => continuous_const,?_⟩
    intro r i
    rw [response,Pi.zero_apply,map_zero]
    rfl
  | add v w _ _ hv hw =>
    obtain ⟨P,_,_,p,g,hg,ev⟩ := hv
    obtain ⟨Q,_,_,q,l,hl,ew⟩ := hw
    refine ⟨P × Q,inferInstance,inferInstance,fun r => (p r,q r),
      fun i u => g i u.1 + l i u.2,
      fun i => ((hg i).comp continuous_fst).add ((hl i).comp continuous_snd),?_⟩
    intro r i
    rw [response,Pi.add_apply,map_add]
    exact congrArg₂ (· + ·) (ev r i) (ew r i)
  | smul c v _ hv =>
    obtain ⟨P,_,_,p,g,hg,ev⟩ := hv
    refine ⟨P,inferInstance,inferInstance,p,fun i u => c * g i u,
      fun i => continuous_const.mul (hg i),?_⟩
    intro r i
    rw [response,Pi.smul_apply,map_smul]
    exact congrArg (c * ·) (ev r i)

/-- Same scalar test, now viewed in the chart of the individual history. -/
def fiber (z : ↥(bundleCore b S).D) (r : ℝ) : ↥(domain (b.chart r) S ℂ) :=
  ⟨(z.val r).val,by rw [b.same r]; exact (z.val r).property⟩

/-- The simultaneous kernel of all represented lapse and shift generators. -/
def Solution (h : ℝ) (Ψ : ↥(full b S)) : Prop :=
  ∀ {N : X → ℝ} {B : X → X} (hn : Regular S ℝ N) (hb : Regular S X B),
    gen b h hn hb Ψ = 0

theorem solution_rep_iff (h : ℝ) (z : ↥(bundleCore b S).D) :
    Solution h ((bundleCore b S).rep z) ↔
      ∀ᵐ r ∂(volume : Measure ℝ), ADM.Slice.Solution h (fiber z r) := by
  constructor
  · intro hs
    have ha (i : Probe S) :
        ∀ᵐ r ∂(volume : Measure ℝ), response b h z.val r i = 0 := by
      have hm := gen_ae b h i.hn i.hb z i.A
      rw [hs i.hn i.hb] at hm
      exact hm.symm.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))
    filter_upwards [(response_coded b h z.val z.property).zero_ae ha] with r hr
    intro N B hn hb
    exact Subtype.ext (funext fun A => hr ⟨N,B,hn,hb,A⟩)
  · intro hs N B hn hb
    refine Subtype.ext (funext fun A => Lp.ext ?_)
    filter_upwards [gen_ae b h hn hb z A,hs,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
      with r hr hk hz
    have he := congrArg (fun v : ↥(domain (b.chart r) S ℂ) => v.val A) (hk hn hb)
    exact hr.trans (he.trans hz.symm)

/-- Any relation between surfaces may be tested in the represented space
or simultaneously on one conull set of histories. -/
theorem rep_rel_iff (R : Surface → Surface → Prop) (z : ↥(bundleCore b S).D) :
    (∀ {A D}, R A D → ((bundleCore b S).rep z).val A = ((bundleCore b S).rep z).val D) ↔
    ∀ᵐ r ∂(volume : Measure ℝ), ∀ {A D}, R A D → (z.val r).val A = (z.val r).val D := by
  constructor
  · intro hs
    let I := {x : Surface × Surface // R x.1 x.2}
    let gap (r : ℝ) (i : I) := (z.val r).val i.val.1 - (z.val r).val i.val.2
    have hg : Coded gap := by
      obtain ⟨P,_,_,p,g,hg,ez⟩ :=
        (mem_raw.mp ((bundleCore b S).mem z.val z.property)).1
      exact ⟨P,inferInstance,inferInstance,p,fun i u => g i.val.1 u - g i.val.2 u,
        fun i => (hg _).sub (hg _),fun r i => congrArg₂ (· - ·) (ez r _) (ez r _)⟩
    have hp (i : I) : ∀ᵐ r ∂(volume : Measure ℝ), gap r i = 0 := by
      have hm := (bundleCore b S).rep_ae z i.val.1
      rw [hs i.property] at hm
      filter_upwards [hm,(bundleCore b S).rep_ae z i.val.2] with r h₁ h₂
      exact sub_eq_zero.mpr (h₁.symm.trans h₂)
    filter_upwards [hg.zero_ae hp] with r hr
    exact fun {A D} hd => sub_eq_zero.mp (hr ⟨(A,D),hd⟩)
  · intro he A D hd
    apply Lp.ext
    filter_upwards [(bundleCore b S).rep_ae z A,(bundleCore b S).rep_ae z D,he]
      with r ha hd' hr using ha.trans ((hr hd).trans hd'.symm)

/-- Scalar solutions in the moving charts are precisely the represented
sections constant on each admissible component of the common patch. -/
theorem Solution.iff_connected {Ψ : ↥(full b S)} (hh : h ≠ 0) :
    Solution h Ψ ↔ ∀ {A D}, Connected b.patch S A D → Ψ.val A = Ψ.val D := by
  obtain ⟨z,rfl⟩ := (bundleCore b S).rep_surjective Ψ
  rw [solution_rep_iff,rep_rel_iff (Connected b.patch S)]
  exact ⟨fun hm => hm.mono fun _ hs => (ADM.Slice.Solution.iff_connected hh).mp hs,
    fun hm => hm.mono fun r hs => (ADM.Slice.Solution.iff_connected (Φ := fiber z r) hh).mpr hs⟩

#print axioms solution_rep_iff
#print axioms rep_rel_iff
#print axioms Solution.iff_connected

end ADM.Slice.Direct
