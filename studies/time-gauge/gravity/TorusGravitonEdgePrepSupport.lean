import TorusGravitonEdgePrepOperator
import TorusBoundaryFinite
import TorusOccupationBounds

/-! # Finite support and a mode cap independent of the number of sites -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open scoped InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllOcc AllMode neutral vacuum)
open AntiWick.Infinite.Occupation (ModeBound fock_mass)
open TorusAtlas.Clip.Boundary (particles)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000
variable {S : Finset Site} {i : Site} {x : ↥neutral} {z : ℂ} {N n : ℕ} {μ : AllOcc}

/-- All quanta belong to selected pairs. Both signs occur equally often. -/
structure PairBox (S : Finset Site) (N : ℕ) (μ : AllOcc) : Prop where
  paired : ∀ j : Site, μ.count (left j) = μ.count (right j)
  cap : ∀ p : AllMode, μ.count p ≤ N
  only : ∀ p ∈ μ, ∃ j ∈ S, p = left j ∨ p = right j

theorem PairBox.unused (h : PairBox S N μ) (hi : i ∉ S) : left i ∉ μ ∧ right i ∉ μ := by
  constructor
  · intro hp
    obtain ⟨j,hj,he⟩ := h.only _ hp
    have hij : i = j := by simpa [left,right] using he
    exact hi (hij.symm ▸ hj)
  · intro hp
    obtain ⟨j,hj,he⟩ := h.only _ hp
    have hij : i = j := by simpa [left,right] using he
    exact hi (hij.symm ▸ hj)

theorem PairBox.insert (h : PairBox S N μ) (hi : i ∉ S) (hn : n ≤ N) :
    PairBox (insert i S) N (seated (left i) (right i) n n μ) := by
  obtain ⟨hl,hr⟩ := h.unused hi
  refine ⟨?_,?_,?_⟩
  · intro j
    have he := h.paired j
    simp only [seated,Multiset.count_add,Multiset.count_replicate]
    simp [left,right] at he ⊢
    rw [he]
  · intro p
    rw [seated,Multiset.count_add,Multiset.count_add,Multiset.count_replicate,
      Multiset.count_replicate]
    by_cases hp : left i = p
    · subst p
      simpa [Ne.symm (distinct i),Multiset.count_eq_zero_of_notMem hl] using hn
    by_cases hq : right i = p
    · subst p
      simpa [hp,Multiset.count_eq_zero_of_notMem hr] using hn
    simpa [hp,hq] using h.cap p
  · intro p hp
    simp only [seated,Multiset.mem_add,Multiset.mem_replicate] at hp
    rcases hp with h₁ | h₂ | h₃
    · exact ⟨i,Finset.mem_insert_self _ _,Or.inl h₁.2⟩
    · exact ⟨i,Finset.mem_insert_self _ _,Or.inr h₂.2⟩
    obtain ⟨j,hj,he⟩ := h.only p h₃
    exact ⟨j,Finset.mem_insert_of_mem hj,he⟩

/-- On the stated support the empty-pair projection fixes the input. -/
theorem empty_of_support (hx : ∀ μ, x.val μ ≠ 0 → PairBox S N μ) (hi : i ∉ S) :
    restricted i 0 0 x = x := by
  refine Subtype.ext (lp.ext (funext fun μ => ?_))
  obtain ⟨a,b,r,hl,hr,rfl⟩ := seated_cover (left i) (right i) μ
  rw [restricted_apply,E_coord hl hr]
  split
  · next he =>
      obtain ⟨rfl,rfl⟩ := he
      rfl
  · next he =>
      by_contra hn
      obtain ⟨hl',hr'⟩ := (hx _ (Ne.symm hn)).unused hi
      apply he
      constructor
      · by_contra ha
        exact hl' (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨ha,rfl⟩)))
      · by_contra hb
        exact hr' (Multiset.mem_add.mpr (Or.inr
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hb,rfl⟩)))))

/-- Any nonzero output coefficient comes from one occupied spectator configuration. -/
theorem prepareAt_support (h : (prepareAt i z N x).val μ ≠ 0) :
    ∃ n ≤ N, ∃ r : AllOcc, x.val r ≠ 0 ∧ μ = seated (left i) (right i) n n r := by
  change (neutral.subtypeL (prepareAt i z N x)) μ ≠ 0 at h
  rw [prepareAt,map_sum,← basis_left,inner_sum] at h
  obtain ⟨n,hn,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul,inner_smul_right,basis_left] at hne
  have hcoeff : (restricted i n 0 x).val μ ≠ 0 := (mul_ne_zero_iff.mp hne).2
  obtain ⟨a,b,r,hl,hr,rfl⟩ := seated_cover (left i) (right i) μ
  rw [restricted_apply,E_coord hl hr] at hcoeff
  split at hcoeff
  · next he =>
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨_,Nat.le_of_lt_succ (Finset.mem_range.mp hn),r,by simpa [seated] using hcoeff,rfl⟩
  · exact (hcoeff rfl).elim

theorem prepareAt_finite (hx : x ∈ particles) (i : Site) (z : ℂ) (N : ℕ) :
    prepareAt i z N x ∈ particles := by
  obtain ⟨F,hF⟩ := hx
  refine ⟨(Finset.range (N+1)).biUnion
    (fun n => F.image (seated (left i) (right i) n n)),?_⟩
  intro μ hμ
  by_contra he
  obtain ⟨n,hn,r,hr,rfl⟩ := prepareAt_support he
  have hm : r ∈ F := by_contra fun h => hr (hF r h)
  exact hμ (Finset.mem_biUnion.mpr ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
    Finset.mem_image_of_mem _ hm⟩)

theorem modeBound_of_support (hu : ‖x‖ = 1) (hx : ∀ μ, x.val μ ≠ 0 → PairBox S N μ)
    (p : AllMode) : ModeBound x.val p (N:ℝ) := by
  intro F
  have hm := (fock_mass x.val).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)
  rw [(fock_mass x.val).tsum_eq,Submodule.norm_coe,hu,one_pow] at hm
  calc
    _ ≤ ∑ μ ∈ F, (N:ℝ) * ‖x.val μ‖^2 := by
      refine Finset.sum_le_sum fun μ _ => ?_
      by_cases he : x.val μ = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((hx μ he).cap p)) (sq_nonneg _)
    _ ≤ N := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hm

#print axioms PairBox.insert
#print axioms empty_of_support
#print axioms prepareAt_support
#print axioms prepareAt_finite
#print axioms modeBound_of_support

end ADM.Quantum.Osgood.Pair.Edge
