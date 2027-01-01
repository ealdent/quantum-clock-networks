import GowdyTomographyLaw

/-! # Compact calibration of a finite design

At most one diagonal point is allowed. Compactness then fixes finitely
many frequency and preparation pairs with a common positive margin.
-/
noncomputable section
namespace ADM.Gowdy.Endpoints.Tomography
open Weyl (Time)
open Real MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000

def UniqueDiagonal (K : Set Point) : Prop :=
  ∀ s r : Time, (s,s) ∈ K → (r,r) ∈ K → s = r

theorem off_diagonal {K : Set Point} (h : ∀ z ∈ K, z.1 ≠ z.2) : UniqueDiagonal K :=
  fun s _ hs _ => (h (s,s) hs rfl).elim

structure Test where
  settings : Finset Setting
  valid : ∀ a ∈ settings, Allowed a
  tol : ℚ
  pos : 0 < tol

def Test.Resolves (T : Test) (K : Set Point) (δ : ℝ) : Prop :=
  ∀ z ∈ K, ∀ w ∈ K, δ ≤ dist (logs z) (logs w) →
    ∃ a ∈ T.settings, 2*(T.tol:ℝ) < |chance z a - chance w a|

private abbrev Index := {a : Setting // Allowed a} × Ioi (0:ℚ)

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

variable {K : Set Point} {z w : Point} {δ : ℝ} {T : Test} {N : ℕ}

theorem separated (h : UniqueDiagonal K) (hz : z ∈ K) (hw : w ∈ K) (hne : z ≠ w) :
    ∃ a : Setting, Allowed a ∧ chance z a ≠ chance w a := by
  by_contra! he
  rcases (recover z.1 z.2 w.1 w.2).mp (fun i l hl => he (i,l) hl) with h'|h'
  · exact hne (Prod.ext h'.1 h'.2)
  · obtain ⟨s,t⟩ := z
    obtain ⟨r,u⟩ := w
    change s = t ∧ r = u at h'
    rcases h' with ⟨rfl,rfl⟩
    exact hne (congrArg (fun v => (v,v)) (h _ _ hz hw))

theorem finite_design (hK : IsCompact K) (hk : UniqueDiagonal K) (hd : 0 < δ) :
    ∃ T : Test, T.Resolves K δ := by
  classical
  let A := (K ×ˢ K) ∩ {p : Point × Point | δ ≤ dist (logs p.1) (logs p.2)}
  have hA : IsCompact A := (hK.prod hK).inter_right
    (isClosed_le continuous_const
      ((logs_continuous.comp continuous_fst).dist (logs_continuous.comp continuous_snd)))
  let O := fun i : Index => {p : Point × Point |
    2*(i.2.val:ℝ) < |chance p.1 i.1.val - chance p.2 i.1.val|}
  have hO (i : Index) : IsOpen (O i) := by
    have hc := chance_continuous i.1.val
    exact isOpen_lt continuous_const ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs
  have cover : A ⊆ ⋃ i, O i := by
    rintro ⟨z,w⟩ ⟨⟨hz,hw⟩,he⟩
    have hne : z ≠ w := fun h => (dist_pos.mp (hd.trans_le he)) (congrArg logs h)
    obtain ⟨a,ha,hn⟩ := separated hk hz hw hne
    obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (half_pos (abs_pos.mpr (sub_ne_zero.mpr hn)))
    have hηq : (0:ℚ) < η := by exact_mod_cast hη
    refine mem_iUnion.mpr ⟨(⟨a,ha⟩,⟨η,hηq⟩),?_⟩
    change 2*(η:ℝ) < |chance z a - chance w a|
    linarith
  obtain ⟨F,hF⟩ := hA.elim_finite_subcover O hO cover
  obtain ⟨η,hη,hmin⟩ := margin F
  refine ⟨⟨F.image (fun i => i.1.val),?_,η,hη⟩,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact i.1.property
  · intro z hz w hw he
    have hp : (z,w) ∈ A := ⟨⟨hz,hw⟩,he⟩
    obtain ⟨i,hi,ho⟩ := mem_iUnion₂.mp (hF hp)
    refine ⟨i.1.val,Finset.mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
    change 2*(i.2.val:ℝ) < |chance z i.1.val - chance w i.1.val| at ho
    have hm : (η:ℝ) ≤ (i.2.val:ℝ) := by exact_mod_cast hmin i hi
    change 2*(η:ℝ) < _
    linarith

abbrev Test.Counts (T : Test) (N : ℕ) := ↥T.settings → Fin (N+1)
abbrev Answer := ℚ × ℚ
def output (q : Answer) : ℝ × ℝ := (q.1,q.2)

def Test.Fits (T : Test) (z : Point) (c : T.Counts N) : Prop :=
  ∀ a : T.settings, |chance z a.val - ((c a).val:ℝ)/N| ≤ (T.tol:ℝ)

def Test.Accurate (T : Test) (K : Set Point) (δ : ℝ) (D : T.Counts N → Answer) : Prop :=
  ∀ z ∈ K, ∀ c, T.Fits z c → dist (logs z) (output (D c)) < δ

theorem Test.Resolves.close (h : T.Resolves K δ) (hz : z ∈ K) (hw : w ∈ K)
    {c : T.Counts N} (hf : T.Fits z c) (hg : T.Fits w c) :
    dist (logs z) (logs w) < δ := by
  by_contra! hh
  obtain ⟨a,ha,hd⟩ := h z hz w hw hh
  obtain ⟨p,q⟩ := abs_le.mp (hf ⟨a,ha⟩)
  obtain ⟨r,u⟩ := abs_le.mp (hg ⟨a,ha⟩)
  exact (not_le.mpr hd) (abs_le.mpr ⟨by linarith,by linarith⟩)

private theorem approx (x : ℝ) (hd : 0 < δ) : ∃ q : ℚ, dist x (q:ℝ) < δ := by
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (show x-δ < x+δ by linarith)
  exact ⟨q,by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem Test.Resolves.table (h : T.Resolves K (δ/2)) (hd : 0 < δ) (N : ℕ) :
    ∃ D : T.Counts N → Answer, T.Accurate K δ D := by
  classical
  have cell (c : T.Counts N) : ∃ q : Answer, ∀ z ∈ K, T.Fits z c →
      dist (logs z) (output q) < δ := by
    by_cases he : ∃ w ∈ K, T.Fits w c
    · obtain ⟨w,hw,hc⟩ := he
      obtain ⟨a,ha⟩ := approx (logs w).1 (half_pos hd)
      obtain ⟨b,hb⟩ := approx (logs w).2 (half_pos hd)
      have hq : dist (logs w) (output (a,b)) < δ/2 := by
        rw [Prod.dist_eq]
        exact max_lt ha hb
      refine ⟨(a,b),fun z hz hf => ?_⟩
      exact lt_of_le_of_lt (dist_triangle _ (logs w) _)
        ((add_lt_add (h.close hz hw hf hc) hq).trans_eq (add_halves δ))
    · exact ⟨(0,0),fun z hz hf => (he ⟨z,hz,hf⟩).elim⟩
  choose D hD using cell
  exact ⟨D,fun z hz c => hD c z hz⟩

#print axioms off_diagonal
#print axioms separated
#print axioms finite_design
#print axioms Test.Resolves.close
#print axioms Test.Resolves.table
end ADM.Gowdy.Endpoints.Tomography
