import SplitSpatialDirection

/-! # The pure creation response of every escaping packet must vanish -/
noncomputable section
namespace ADM.SplitWick.Domain.Spatial
open TorusSpace SplitADM Grid Wave
open Wave.Cube (Frequency)
open Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

open MvPolynomial (coeff)

theorem probe_support (A : Amplitude) (h : Coeff) (i : Mode ⊕ Mode) (hi : i ∉ creation h.support) :
    probe A h i = 0 := by
  rcases i with ⟨k,i⟩|⟨k,i⟩
  · have hk : k ∉ h.support := fun hk => hi
      (Finset.mem_image.mpr ⟨(k,i),Finset.mem_product.mpr ⟨hk,Finset.mem_univ _⟩,rfl⟩)
    simp [probe,Finsupp.notMem_support_iff.mp hk]
  · rfl

theorem probe_bound (A : Amplitude) {M : ℝ} (hm : 0 ≤ M) (h : Coeff) (hh : ∀ k, |h k| ≤ M)
    (i : Mode ⊕ Mode) : ‖probe A h i‖ ≤ (∑ j, |A j|) * M / |Cube.scale| := by
  rcases i with ⟨k,i⟩|⟨k,i⟩
  · rw [probe,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (Finset.single_le_sum (f:=fun j => |A j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)) (hh k) (abs_nonneg _) (by positivity)) (abs_nonneg _)
  rw [probe,norm_zero]
  positivity

theorem from_creation {e : Mode ⊕ Mode →₀ ℕ} {S : Finset Frequency}
    (h : e.support ⊆ creation S) (he : size e = 2) :
    ∃ d : Occupation, e = d.sumElim 0 ∧ Covers S d ∧ size d = 2 := by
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
  change size (d.sumElim (0:Occupation)) = 2 at he
  rwa [size_pair,(size_zero _).mpr rfl,add_zero] at he

private theorem coefficient_bound {n : Occupation} {a z : ℂ}
    {δ : ℝ} (h : ‖(Real.sqrt (weight n):ℂ)*a*z‖ < δ * ‖a‖) :
    ‖z‖ ≤ δ := by
  have hs := Real.one_le_sqrt.mpr (weight_ge_one n)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at h
  apply le_of_lt
  apply lt_of_mul_lt_mul_right _ (norm_nonneg a)
  refine lt_of_le_of_lt ?_ h
  rw [mul_comm ‖z‖]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg a) hs) (norm_nonneg _)

variable {X : Vec R} {B : NormalForm} {v : States}

theorem high_estimate (hB : Encodes Cube.scale (shiftData X) B)
    (hv : v ≠ 0) (hb : BoundedColumn B v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Finset Frequency, ∀ h : Coeff, Disjoint h.support K →
      ∃ (T : Finset Frequency) (P : Input T), Represents X P ∧ h.support ⊆ T ∧
        ∀ e : Mode ⊕ Mode →₀ ℕ, e.support ⊆ creation h.support → size e = 2 →
          ‖coeff e (substitute Cube.scale T P)‖ ≤ δ := by
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hv
  have ha := MvPolynomial.mem_support_iff.mp hm
  have he : 0 < δ * ‖coeff m v‖ :=
    mul_pos (by positivity) (norm_pos_iff.mpr ha)
  obtain ⟨S,hS⟩ := finite_tail hb he
  let K := external (v.support ∪ S)
  refine ⟨K,?_⟩
  intro h hk
  let T := h.support ∪ K
  obtain ⟨P,hp,hread⟩ := hB T
  have hP : Represents X P := hp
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
  rw [new_particles hr hP.degree hs v (fun n hn => hnew n (Finset.mem_union_left S hn))
    m hm hmd ht] at ho
  exact coefficient_bound ho

theorem response_decay (hB : Encodes Cube.scale (shiftData X) B) (hv : v ≠ 0)
    (hb : BoundedColumn B v) (A : Amplitude) {u : ℕ → R} (hu : Escapes u) :
    Tendsto (fun n => response X A (u n)) atTop (𝓝 0) := by
  obtain ⟨c,M,K,hM,hc,hc',hc'',hce⟩ := hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let L := (∑ j, |A j|) * M / |Cube.scale|
  let C : ℝ := 3^(K*9) * L^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hp := add_pos_of_nonneg_of_pos hC zero_lt_one
  let δ := ε/(C+1)
  have hδ : 0 < δ := div_pos hε hp
  obtain ⟨S,hS⟩ := high_estimate hB hv hb hδ
  filter_upwards [hce S] with n hn
  obtain ⟨T,P,hP,ht,he⟩ := hS (c n) hn
  have hk := (creation_size (c n).support).trans (Nat.mul_le_mul_right 9 (hc'' n))
  have hsmall := eval_small _ (hP.degree.subst Cube.scale) _ _ (probe_support A (c n)) hk hδ.le
    (probe_bound A hM (c n) (hc' n)) he
  rw [creation_response hP ht,hc,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs] at hsmall
  have hr : δ*(C+1) = ε := div_mul_cancel₀ _ hp.ne'
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt hsmall
  calc
    _ = δ*C := by unfold C L; ring
    _ < ε := by linarith

#print axioms probe_support
#print axioms probe_bound
#print axioms from_creation
#print axioms high_estimate
#print axioms response_decay
end ADM.SplitWick.Domain.Spatial
