import SignalInfo.Sharp.Variational
import SignalInfo.Sharp.Prior

/-! The joint hypograph for a linear score and entropy. The diagonal is an
output coordinate. In particular, limit matrices can be singular and can
have zero diagonal entries. -/
noncomputable section
namespace SignalRead.Sharp
open SignalInfo Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- Entrywise nonnegative real density matrices with arbitrary diagonal. -/
def freeDensities (n : ℕ) : Set (RMat (Fin n)) :=
  {G | G.PosSemidef ∧ G.trace = 1 ∧ ∀ i j, 0 ≤ G i j}

private theorem closedFree : IsClosed (freeDensities n) := by
  have ps : IsClosed {G : RMat (Fin n) | G.PosSemidef} := by
    have e : {G : RMat (Fin n) | G.PosSemidef} =
        {G | Gᴴ = G} ∩ ⋂ x : Fin n → ℝ, {G | 0 ≤ x ⬝ᵥ G.mulVec x} := by
      ext G
      simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,PosSemidef,star_trivial]
      rfl
    rw [e]
    refine (isClosed_eq (by fun_prop) continuous_id).inter
      (isClosed_iInter fun x => isClosed_le continuous_const ?_)
    simp only [dotProduct,mulVec]
    fun_prop
  have nn : IsClosed {G : RMat (Fin n) | ∀ i j, 0 ≤ G i j} := by
    simp_rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (by fun_prop)
  exact ps.inter ((isClosed_eq continuous_id.matrix_trace continuous_const).inter nn)

theorem freeDensitiesCompact (n : ℕ) : IsCompact (freeDensities n) := by
  let box : Set (RMat (Fin n)) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have k : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine k.of_isClosed_subset closedFree ?_
  rintro G ⟨ps,tr,nn⟩ i _ j _
  refine ⟨nn i j,?_⟩
  have di (a : Fin n) : G a a ≤ 1 := by
    rw [← tr]
    exact single_le_sum (f := fun k => G k k) (fun k _ => nn k k) (mem_univ a)
  have sym : G j i = G i j := by simpa using ps.isHermitian.apply i j
  have h := ps.2 (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial,mulVec_sub,dotProduct_sub,sub_dotProduct,mulVec_single_one,
    single_dotProduct,one_mul,col_apply,sym] at h
  linarith [di i,di j]

theorem freeEntropyContinuous [NeZero n] :
    ContinuousOn seriesEntropy (freeDensities n) := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_seqContinuous]
  intro A G l
  have c : Continuous (fun H : freeDensities n => toComplex H.val) := by
    exact continuous_subtype_val.matrix_map Complex.continuous_ofReal
  have s := entropySeq (toComplex_posSemidef G.property.1)
    (fun k => toComplex_posSemidef (A k).property.1) ((c.tendsto G).comp l)
  change Tendsto (fun k => seriesEntropy (A k).val) atTop (𝓝 (seriesEntropy G.val))
  simp_rw [seriesEntropy_eq_vNEntropy G.property.1 G.property.2.1,
    fun k => seriesEntropy_eq_vNEntropy (A k).property.1 (A k).property.2.1]
  exact s

abbrev ScoreSpace (n : ℕ) := (Fin n → ℝ) × ℝ × ℝ

/-- The second and third coordinates can decrease without bound. -/
def scoreRegion (L : RMat (Fin n) →ₗ[ℝ] ℝ) : Set (ScoreSpace n) :=
  {x | ∃ G ∈ freeDensities n, x.1 = G.diag ∧ x.2.1 ≤ L G ∧ x.2.2 ≤ seriesEntropy G}

theorem scoreRegionClosed [NeZero n] (L : RMat (Fin n) →ₗ[ℝ] ℝ) :
    IsClosed (scoreRegion L) := by
  letI : CompactSpace (freeDensities n) := isCompact_iff_compactSpace.mp (freeDensitiesCompact n)
  let A := {x : ScoreSpace n × freeDensities n |
    x.1.1 = x.2.val.diag ∧ x.1.2.1 ≤ L x.2.val ∧ x.1.2.2 ≤ seriesEntropy x.2.val}
  have c : Continuous (fun G : freeDensities n => seriesEntropy G.val) :=
    continuousOn_iff_continuous_restrict.mp freeEntropyContinuous
  have cl : IsClosed A :=
    (isClosed_eq continuous_fst.fst (continuous_snd.subtype_val.matrix_diag)).inter
      ((isClosed_le continuous_fst.snd.fst
        (L.continuous_of_finiteDimensional.comp continuous_snd.subtype_val)).inter
        (isClosed_le continuous_fst.snd.snd (c.comp continuous_snd)))
  have eq : scoreRegion L = Prod.fst '' A := by
    ext x
    constructor
    · rintro ⟨G,g,h⟩
      exact ⟨(x,⟨G,g⟩),h,rfl⟩
    · rintro ⟨⟨y,G⟩,h,rfl⟩
      exact ⟨G.val,G.property,h⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace A cl

theorem scoreRegionConvex (L : RMat (Fin n) →ₗ[ℝ] ℝ) :
    Convex ℝ (scoreRegion L) := by
  rintro x ⟨G,⟨g,tr,gn⟩,gx,gy,gz⟩ y ⟨H,⟨h,ur,hn⟩,hx,hy,hz⟩ a b ha hb ab
  refine ⟨a • G + b • H,⟨(g.smul ha).add (h.smul hb),?_,?_⟩,?_,?_,?_⟩
  · rw [trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,tr,ur,mul_one,mul_one,ab]
  · intro i j
    exact add_nonneg (mul_nonneg ha (gn i j)) (mul_nonneg hb (hn i j))
  · simp only [Prod.fst_add,Prod.smul_fst,gx,hx]
    rfl
  · rw [map_add,map_smul,map_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left gy ha) (mul_le_mul_of_nonneg_left hy hb)
  · have l : b ≤ 1 := by linarith
    have e := strong_entropy g tr h ur hb l
    unfold between at e
    rw [show 1-b = a by linarith] at e
    have nn : 0 ≤ deviation G H := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    change a * x.2.2 + b * y.2.2 ≤ _
    exact (add_le_add (mul_le_mul_of_nonneg_left gz ha) (mul_le_mul_of_nonneg_left hz hb)).trans
      ((le_add_of_nonneg_right (by positivity)).trans e)

end SignalRead.Sharp
