import GowdyStatLaw

/-! # Finite calibration over a compact positive time range

For each separated pair of times, some harmonic gives a detectable
difference in hit probabilities. A finite subcover fixes all tested
harmonics and one common strictly positive rational tolerance.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter ADM.Quantum.HJ
open scoped Topology NNReal
set_option maxHeartbeats 1150000


structure Test where
  modes : Finset ℕ
  tol : ℚ
  pos : 0 < tol

def Test.Resolves (T : Test) (s : ℝ) (K : Set ℝ) (δ : ℝ) : Prop :=
  ∀ t ∈ K, ∀ u ∈ K, δ ≤ |log t-log u| →
    ∃ n ∈ T.modes, 2*(T.tol:ℝ) < |signal s t n - signal s u n|

theorem Test.tol_pos (T : Test) : (0:ℝ) < T.tol := by exact_mod_cast T.pos

private abbrev Index := ℕ × Ioi (0:ℚ)

private theorem margin (F : Finset Index) :
    ∃ η : ℚ, 0 < η ∧ ∀ i ∈ F, η ≤ i.2.val := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨η,hη,hF⟩ := ih
    refine ⟨min i.2.val η,lt_min i.2.property hη,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with e|h
    · subst j
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (hF j h)

variable {s δ t u : ℝ} {K : Set ℝ} {T : Test} {N : ℕ}

theorem finite_test (hs : 0 < s) (hinj : Separates s) (hK : IsCompact K) (hk : K ⊆ Ioi 0)
    (hd : 0 < δ) : ∃ T : Test, T.Resolves s K δ := by
  let J := log '' K
  have hJ : IsCompact J :=
    hK.image_of_continuousOn (continuousOn_log.mono fun _ hx => ne_of_gt (hk hx))
  let A := (J ×ˢ J) ∩ {p : ℝ × ℝ | δ ≤ |p.1-p.2|}
  have hA : IsCompact A := (hJ.prod hJ).inter_right
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
  let O := fun i : Index =>
    {p : ℝ × ℝ | 2 * (i.2.val:ℝ) <
      |signal s (exp p.1) i.1 - signal s (exp p.2) i.1|}
  have hO (i : Index) : IsOpen (O i) := by
    have hc := signal_continuous hs i.1
    exact isOpen_lt continuous_const ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs
  have cover : A ⊆ ⋃ i, O i := by
    intro p hp
    have he : ∃ n, signal s (exp p.1) n ≠ signal s (exp p.2) n := by
      by_contra! h
      have he := hinj _ _ (exp_pos _) (exp_pos _) (fun n => (signal_eq_iff n).mp (h n))
      have hh : δ ≤ |p.1-p.2| := hp.2
      rw [exp_injective he,sub_self,abs_zero] at hh
      exact hd.not_ge hh
    obtain ⟨n,hn⟩ := he
    obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (half_pos (abs_pos.mpr (sub_ne_zero.mpr hn)))
    have hηq : (0:ℚ) < η := by exact_mod_cast hη
    refine mem_iUnion.mpr ⟨(n,⟨η,hηq⟩),?_⟩
    change 2*(η:ℝ) < |signal s (exp p.1) n - signal s (exp p.2) n|
    linarith
  obtain ⟨F,hF⟩ := hA.elim_finite_subcover O hO cover
  obtain ⟨η,hη,hmin⟩ := margin F
  refine ⟨⟨F.image Prod.fst,η,hη⟩,?_⟩
  intro t ht u hu he
  have hp : (log t,log u) ∈ A := ⟨⟨⟨t,ht,rfl⟩,⟨u,hu,rfl⟩⟩,he⟩
  obtain ⟨i,hi,ho⟩ := mem_iUnion₂.mp (hF hp)
  refine ⟨i.1,Finset.mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
  change 2*(i.2.val:ℝ) < |signal s (exp (log t)) i.1 - signal s (exp (log u)) i.1| at ho
  rw [exp_log (hk ht),exp_log (hk hu)] at ho
  have hm : (η:ℝ) ≤ (i.2.val:ℝ) := by exact_mod_cast hmin i hi
  change 2*(η:ℝ) < _
  linarith

/-- One count from 0 to N per tested harmonic. -/
abbrev Test.Counts (T : Test) (N : ℕ) := ↥T.modes → Fin (N+1)

theorem Test.counts_card (T : Test) (N : ℕ) :
    Fintype.card (T.Counts N) = (N+1)^T.modes.card := by
  simp [Counts]

def Test.Fits (T : Test) (s t : ℝ) (C : T.Counts N) : Prop :=
  ∀ i : T.modes, |signal s t i.val - ((C i).val:ℝ)/(N:ℝ)| ≤ (T.tol:ℝ)

theorem Test.Resolves.close (h : T.Resolves s K δ) (ht : t ∈ K) (hu : u ∈ K)
    {C : T.Counts N} (hf : T.Fits s t C) (hg : T.Fits s u C) : |log t-log u| < δ := by
  by_contra! hh
  obtain ⟨n,hn,hd⟩ := h t ht u hu hh
  obtain ⟨a,b⟩ := abs_le.mp (hf ⟨n,hn⟩)
  obtain ⟨c,e⟩ := abs_le.mp (hg ⟨n,hn⟩)
  exact (not_le.mpr hd) (abs_le.mpr ⟨by linarith,by linarith⟩)

def Test.Accurate (T : Test) (s : ℝ) (K : Set ℝ) (δ : ℝ) (D : T.Counts N → ℚ) : Prop :=
  ∀ t ∈ K, ∀ C, T.Fits s t C → |log t-(D C:ℝ)| < δ

/-- Precompute a rational answer for every possible vector of counts. -/
theorem Test.Resolves.table (h : T.Resolves s K (δ/2)) (hd : 0 < δ) (N : ℕ) :
    ∃ D : T.Counts N → ℚ, T.Accurate s K δ D := by
  classical
  have cell (C : T.Counts N) : ∃ d : ℚ, ∀ t ∈ K, T.Fits s t C → |log t-(d:ℝ)| < δ := by
    by_cases he : ∃ u ∈ K, T.Fits s u C
    · obtain ⟨u,hu,hc⟩ := he
      obtain ⟨d,a,b⟩ := exists_rat_btwn (show log u-δ/2 < log u + δ/2 by linarith)
      refine ⟨d,fun t ht hf => ?_⟩
      obtain ⟨ha,hb⟩ := abs_lt.mp (h.close ht hu hf hc)
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · exact ⟨0,fun t ht hf => (he ⟨t,ht,hf⟩).elim⟩
  choose D hD using cell
  exact ⟨D,fun t ht C => hD C t ht⟩

#print axioms finite_test
#print axioms Test.counts_card
#print axioms Test.Resolves.close
#print axioms Test.Resolves.table
end ADM.Gowdy.UV.Stat
