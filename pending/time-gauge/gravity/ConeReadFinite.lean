import ConeReadLaw

/-! # Finite threshold readings of a continuous shape clock

On a compact positive volume range, a finite list of rational cuts
distinguishes all volumes separated by a specified log resolution.
The tolerance can also be taken rational. -/
noncomputable section
namespace ADM.Cone.Volume.Read
open KG Set
set_option maxHeartbeats 950000

structure Test where
  cuts : Finset ℚ
  tol : ℚ
  pos : 0 < tol

def Test.Fits (T : Test) (Ψ : Field) (V : ℝ) (data : ℚ → ℝ) : Prop :=
  ∀ r ∈ T.cuts, |tail (slice Ψ V) r - data r| ≤ (T.tol : ℝ)

def Test.Resolves (T : Test) (Ψ : Field) (K : Set ℝ) (δ : ℝ) : Prop :=
  ∀ V ∈ K, ∀ W ∈ K, δ ≤ |Real.log V - Real.log W| →
    ∃ r ∈ T.cuts, 2 * (T.tol : ℝ) < |tail (slice Ψ V) r - tail (slice Ψ W) r|

variable {g : ℝ → ℂ} {Ψ : Field} {v κ q δ V W : ℝ} {K : Set ℝ} {T : Test}

/-- A calibrated test controls the entire set of compatible readings. -/
theorem Test.Resolves.close (h : T.Resolves Ψ K δ) (hV : V ∈ K) (hW : W ∈ K)
    {data : ℚ → ℝ} (hf : T.Fits Ψ V data) (hg : T.Fits Ψ W data) :
    |Real.log V - Real.log W| < δ := by
  by_contra! ht
  obtain ⟨r,hr,hd⟩ := h V hV W hW ht
  obtain ⟨ha,hb⟩ := abs_le.mp (hf r hr)
  obtain ⟨hc,he⟩ := abs_le.mp (hg r hr)
  exact (not_le.mpr hd) (abs_le.mpr ⟨by linarith,by linarith⟩)

private abbrev Index := ℚ × Ioi (0 : ℚ)

private theorem margin (s : Finset Index) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ i ∈ s, ε ≤ i.2.val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨ε,he,hε⟩ := ih
    refine ⟨min i.2.val ε,lt_min i.2.property he,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with h|h
    · subst j
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (hε j h)

theorem finite_test (hv : 0 < v) (hq : 0 ≤ q)
    (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) (hne : g ≠ 0)
    (hpos : Sign.Positive g) (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ)
    (hK : IsCompact K) (hk : K ⊆ Ioi 0) (hd : 0 < δ) :
    ∃ T : Test, T.Resolves Ψ K δ := by
  let J := Real.log '' K
  have hJ : IsCompact J :=
    hK.image_of_continuousOn (Real.continuousOn_log.mono fun _ hx => ne_of_gt (hk hx))
  let A := (J ×ˢ J) ∩ {p : ℝ × ℝ | δ ≤ |p.1-p.2|}
  have ha : IsCompact A := (hJ.prod hJ).inter_right
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
  let O := fun i : Index =>
    {p : ℝ × ℝ | 2 * (i.2.val : ℝ) < |law Ψ p.1 i.1 - law Ψ p.2 i.1|}
  have hO (i : Index) : IsOpen (O i) := by
    have hc := law_continuous hv hg sg hne hp hi (i.1 : ℝ)
    exact isOpen_lt continuous_const ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs
  have hcov : A ⊆ ⋃ i, O i := by
    intro p h
    have ht : p.1 ≠ p.2 := by
      intro e
      have hh : δ ≤ |p.1-p.2| := h.2
      rw [e,sub_self,abs_zero] at hh
      exact hd.not_ge hh
    obtain ⟨r,hr⟩ := rational_separates hv hq hg sg hne hpos hp hi ht
    obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (half_pos (abs_pos.mpr (sub_ne_zero.mpr hr)))
    have hηq : (0:ℚ) < η := by exact_mod_cast hη
    refine mem_iUnion.mpr ⟨(r,⟨η,hηq⟩),?_⟩
    change 2*(η:ℝ) < |law Ψ p.1 r - law Ψ p.2 r|
    linarith
  obtain ⟨s,hs⟩ := ha.elim_finite_subcover O hO hcov
  obtain ⟨ε,he,hε⟩ := margin s
  refine ⟨⟨s.image Prod.fst, ε, he⟩, ?_⟩
  intro V hV W hW ht
  have hpair : (Real.log V,Real.log W) ∈ A :=
    ⟨⟨⟨V,hV,rfl⟩,⟨W,hW,rfl⟩⟩,ht⟩
  obtain ⟨i,hi,ho⟩ := mem_iUnion₂.mp (hs hpair)
  refine ⟨i.1, Finset.mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
  change 2*(i.2.val:ℝ) < |law Ψ (Real.log V) i.1 - law Ψ (Real.log W) i.1| at ho
  rw [law, law, Real.exp_log (hk hV), Real.exp_log (hk hW)] at ho
  have hε' : (ε:ℝ) ≤ (i.2.val:ℝ) := by exact_mod_cast hε i hi
  change 2*(ε:ℝ) < _
  linarith

theorem interval_test (hv : 0 < v) (hq : 0 ≤ q)
    (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) (hne : g ≠ 0)
    (hpos : Sign.Positive g) (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ)
    {a b : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    ∃ T : Test, T.Resolves Ψ (Icc a b) δ :=
  finite_test hv hq hg sg hne hpos hp hi isCompact_Icc
    (fun _ hx => ha.trans_le hx.1) hd

theorem tensor_reading {M : ℝ} (hm : 0 < M) (c : ℝ) (k : ℕ)
    {a b : ℝ} (ha : 0 < a) (hd : 0 < δ) :
    ∃ Ψ, Physical (speed M) (M*c) (coupling M k) Ψ ∧ Starts (M*c) shapePacket Ψ ∧
      ∃ T : Test, T.Resolves Ψ (Icc a b) δ := by
  obtain ⟨Ψ,hp,hi,_⟩ := explicit_tensor_clock hm c k
  exact ⟨Ψ,hp,hi,interval_test (speed_pos hm) (coupling_nonneg hm k)
    shapePacket_c2 shapePacket_compact shapePacket_ne shapePacket_positive hp hi ha hd⟩

#print axioms Test.Resolves.close
#print axioms finite_test
#print axioms interval_test
#print axioms tensor_reading
end ADM.Cone.Volume.Read
