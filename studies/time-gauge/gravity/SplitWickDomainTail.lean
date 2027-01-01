import SplitWickDomainBounds
import SplitWickDomainDirection

/-! # Boundedness forces all high-frequency degree-ten coefficients to decay -/
noncomputable section
namespace ADM.SplitWick.Domain
open TorusSpace SplitADM Grid Wave
open Wave.Cube (Frequency)
open Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

open MvPolynomial (coeff)

abbrev States := Poly Frequency Slot
abbrev NormalForm := Form Frequency Slot

def creation (S : Finset Frequency) : Finset (Mode ⊕ Mode) :=
  (S ×ˢ Finset.univ).image Sum.inl

theorem creation_size (S : Finset Frequency) : (creation S).card ≤ S.card * 9 := by
  have h : Fintype.card Slot = 9 := by simp [Slot,I]
  rw [creation,Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_product,Finset.card_univ,h]

theorem probe_support (h : Coeff) (i : Mode ⊕ Mode) (hi : i ∉ creation h.support) :
    probe h i = 0 := by
  rcases i with ⟨k,i,j⟩|⟨k,i,j⟩
  · have hk : k ∉ h.support := fun hk => hi
      (Finset.mem_image.mpr ⟨(k,i,j),Finset.mem_product.mpr ⟨hk,Finset.mem_univ _⟩,rfl⟩)
    simp [probe,Finsupp.notMem_support_iff.mp hk]
  · rfl

theorem probe_bound {M : ℝ} (hm : 0 ≤ M) (h : Coeff) (hh : ∀ k, |h k| ≤ M)
    (i : Mode ⊕ Mode) : ‖probe h i‖ ≤ M / |Cube.scale| := by
  rcases i with ⟨k,i,j⟩|⟨k,i,j⟩
  · by_cases he : i = j
    · simp only [probe,he,if_true,norm_div,Complex.norm_real,Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (hh k) (abs_nonneg _)
    simp only [probe,if_neg he,norm_zero]
    positivity
  simp only [probe,norm_zero]
  positivity

def external (S : Finset Occupation) : Finset Frequency :=
  S.biUnion fun n => n.support.image Prod.fst

theorem external_covers {n : Occupation} {S : Finset Occupation} (hn : n ∈ S) :
    Covers (external S) n := by
  intro k hk i
  apply Finsupp.notMem_support_iff.mp
  intro he
  exact hk (Finset.mem_biUnion.mpr ⟨n,hn,Finset.mem_image.mpr ⟨(k,i),he,rfl⟩⟩)

theorem from_creation {e : Mode ⊕ Mode →₀ ℕ} {S : Finset Frequency}
    (h : e.support ⊆ creation S) (he : size e = 10) :
    ∃ d : Occupation, e = d.sumElim 0 ∧ Covers S d ∧ size d = 10 := by
  obtain ⟨⟨d,r⟩,rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective e
  change (d.sumElim r).support ⊆ creation S at h
  have hr : r = 0 := by
    apply Finsupp.ext
    intro i
    have hi : Sum.inr i ∉ (d.sumElim r).support := fun hi => by
      have := h hi
      simp [creation] at this
    simpa only [Finsupp.sumElim_inl,Finsupp.sumElim_inr] using (Finsupp.notMem_support_iff.mp hi)
  subst r
  refine ⟨d,rfl,?_,?_⟩
  · intro k hk i
    have hi : Sum.inl (k,i) ∉ (d.sumElim (0:Occupation)).support := fun hi => by
      have := h hi
      simp [creation,hk] at this
    simpa only [Finsupp.sumElim_inl,Finsupp.sumElim_inr] using (Finsupp.notMem_support_iff.mp hi)
  change size (d.sumElim (0:Occupation)) = 10 at he
  rwa [size_pair,(size_zero _).mpr rfl,add_zero] at he

private theorem coefficient_bound {n : Occupation} {a z : ℂ}
    {δ : ℝ} (h : ‖(Real.sqrt (weight n):ℂ)*a*z‖ < δ/768 * ‖a‖) :
    ‖((2:ℂ)^10-256)*z‖ ≤ δ := by
  have hs := Real.one_le_sqrt.mpr (weight_ge_one n)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have hz : ‖z‖ < δ/768 := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg a)
    refine lt_of_le_of_lt ?_ h
    rw [mul_comm ‖z‖]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg a) hs) (norm_nonneg _)
  have ht : (2:ℂ)^10-256 = ((768:ℝ):ℂ) := by norm_num
  rw [ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith

variable {f : R} {B : NormalForm} {v : States}

/-- For any fixed coefficient of the input, the output at that occupation
plus ten fresh particles sees just this coefficient and the degree-ten symbol. -/
theorem high_estimate (hB : Encodes Cube.scale (normalData f) B)
    (hv : v ≠ 0) (hb : BoundedColumn B v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Finset Frequency, ∀ h : Coeff, Disjoint h.support K →
      ∃ (T : Finset Frequency) (P : Input T), Represents f P ∧ h.support ⊆ T ∧
        ∀ e : Mode ⊕ Mode →₀ ℕ, e.support ⊆ creation h.support → size e = 10 →
          ‖coeff e (topTen (substitute Cube.scale T P))‖ ≤ δ := by
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hv
  have ha := MvPolynomial.mem_support_iff.mp hm
  have he : 0 < δ/768 * ‖coeff m v‖ :=
    mul_pos (by positivity) (norm_pos_iff.mpr ha)
  obtain ⟨S,hS⟩ := finite_tail hb he
  let K := external (v.support ∪ S)
  refine ⟨K,?_⟩
  intro h hk
  let T := h.support ∪ K
  obtain ⟨P,hp,hread⟩ := hB T
  have hP : Represents f P := hp
  have hr : Reads Cube.scale B P := hread
  refine ⟨T,P,hP,Finset.subset_union_left,?_⟩
  intro e he he'
  obtain ⟨d,rfl,hd,hs⟩ := from_creation he he'
  have hnew (n : Occupation) (hn : n ∈ v.support ∪ S) : Fresh d n := by
    rintro ⟨k,i⟩ hdi
    have hkin : k ∈ h.support := by_contra fun hkn => hdi (hd k hkn i)
    exact external_covers hn k (Finset.disjoint_left.mp hk hkin) i
  have hbad : m+d ∉ S := by
    intro hmd
    apply (show d ≠ 0 from fun hh => by have := (size_zero _).mpr hh; omega)
    apply Finsupp.ext
    intro i
    by_contra hi
    have hz := hnew _ (Finset.mem_union_right _ hmd) i hi
    rw [Finsupp.add_apply] at hz
    exact hi (show d i = 0 by omega)
  have ht : ∀ n ∈ v.support, Covers T n := fun n hn k hk' =>
    external_covers (Finset.mem_union_left S hn) k
      (fun hkin => hk' (Finset.mem_union_right _ hkin))
  have hmd : Covers T (m+d) := by
    intro k hkn i
    rw [Finsupp.add_apply,ht m hm k hkn i,hd k
      (fun hh => hkn (Finset.mem_union_left _ hh)) i,zero_add]
  have ho := hS _ hbad
  rw [hr.new_particles hP.degree hs v (fun n hn => hnew n (Finset.mem_union_left S hn))
    m hm hmd ht] at ho
  rw [coeff_top,he']
  exact coefficient_bound ho

#print axioms creation_size
#print axioms probe_support
#print axioms probe_bound
#print axioms external_covers
#print axioms from_creation
#print axioms high_estimate
end ADM.SplitWick.Domain
