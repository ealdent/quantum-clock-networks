import ModularTime.Pairing

/-! Finite layer sums and a fractional two-point extremum on a line.
The functions can be unsorted and can have equal values. -/
namespace ModularTime.Mixed
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

def partMass (w : I → ℝ) (s : Finset I) := ∑ i ∈ s, w i
def above (w f : I → ℝ) (t : ℝ) := partMass w (univ.filter fun i => t ≤ f i)

theorem compare_layers (w f g : I → ℝ) (p : ∀ i, 0 ≤ w i) (a : ∀ i, 0 ≤ f i)
    (b : ∀ i, 0 ≤ g i) {C : ℝ} (m : ℝ) (m0 : 0 ≤ m)
    (mass : ∀ t, 0 < t → t ≤ m → above w f t ≤ C + above w g t) :
    ∑ i, w i * min (f i) m ≤ C*m + ∑ i, w i * min (g i) m := by
  classical
  suffices aux : ∀ s : Finset I, ∀ t : ℝ, 0 ≤ t → t ≤ m →
      (∀ i, 0 < f i → f i < t → i ∈ s) →
      ∑ i, w i * min (f i) t ≤ C*t + ∑ i, w i * min (g i) t from
    aux univ m m0 le_rfl (fun i _ _ => mem_univ i)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro t ht top inc
    rcases ht.eq_or_lt with rfl|ht
    · simp [min_eq_right (a _),min_eq_right (b _)]
    obtain ⟨u,nu,ut,gap,prior⟩ :
        ∃ u : ℝ, 0 ≤ u ∧ u ≤ t ∧ (∀ i, f i < t → f i ≤ u) ∧
        ∑ i, w i * min (f i) u ≤ C*u + ∑ i, w i * min (g i) u := by
      by_cases h : ∃ i, 0 < f i ∧ f i < t
      · let l := univ.filter fun i => 0 < f i ∧ f i < t
        obtain ⟨j,hj,maxj⟩ := l.exists_max_image f (by
          obtain ⟨i,hi⟩ := h
          exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)
        obtain ⟨x,y⟩ := (mem_filter.mp hj).2
        refine ⟨f j,x.le,y.le,fun i hi => ?_,ih _ (erase_ssubset (inc j x y)) _ x.le
          (y.le.trans top) ?_⟩
        · rcases (a i).eq_or_lt with e|e
          · exact e ▸ x.le
          · exact maxj i (mem_filter.mpr ⟨mem_univ i,e,hi⟩)
        · exact fun i q r => mem_erase.mpr ⟨fun z => (z ▸ r).false,inc i q (r.trans y)⟩
      · push Not at h
        exact ⟨0,le_rfl,ht.le,fun i hi => le_of_not_gt fun q => (h i q).not_gt hi,
          by simp [min_eq_right (a _),min_eq_right (b _)]⟩
    have step (v : I → ℝ) :
        above w v t * (t-u) ≤ ∑ i, w i * min (v i) t - ∑ i, w i * min (v i) u := by
      rw [above,partMass,sum_mul,sum_filter,← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      split
      · next hi => rw [min_eq_right hi,min_eq_right (ut.trans hi)]; ring_nf; exact le_rfl
      · rw [← mul_sub]
        exact mul_nonneg (p i) (sub_nonneg.mpr (min_le_min le_rfl ut))
    have step' : ∑ i, w i * min (f i) t - ∑ i, w i * min (f i) u ≤
        above w f t * (t-u) := by
      rw [above,partMass,sum_mul,sum_filter,← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      split
      · next hi => rw [min_eq_right hi,min_eq_right (ut.trans hi),mul_sub]
      · next hi =>
        have r := gap i (lt_of_not_ge hi)
        rw [min_eq_left (r.trans ut),min_eq_left r,sub_self]
    linarith only [step g,step',prior,mul_le_mul_of_nonneg_right (mass t ht top)
      (sub_nonneg.mpr ut)]

def Packed (x w : I → ℝ) (g : ℝ) : Prop :=
  ∀ s : Finset I, (∀ i ∈ s, ∀ j ∈ s, |x i-x j| < g) → partMass w s ≤ 1

omit [Fintype I] in
theorem twice {x w : I → ℝ} {g : ℝ} (pack : Packed x w g) (p : ∀ i, 0 ≤ w i)
    (s l : Finset I) (sub : s ⊆ l)
    (cross : ∀ i ∈ s, ∀ j ∈ l, |x i| + |x j| < g) (ne : s.Nonempty) :
    partMass w s + partMass w l ≤ 2 := by
  classical
  obtain ⟨k,hk,high⟩ := s.exists_max_image (fun i => |x i|) ne
  let a := |x k|
  let u := l.filter (fun i => -a ≤ x i)
  let v := l.filter (fun i => x i ≤ a)
  have A : partMass w u ≤ 1 := by
    refine pack u fun i hi j hj => ?_
    obtain ⟨il,ix⟩ := mem_filter.mp hi
    obtain ⟨jl,jx⟩ := mem_filter.mp hj
    dsimp [a] at ix jx
    rw [abs_lt]
    constructor <;> linarith [cross k hk i il,cross k hk j jl,le_abs_self (x i),le_abs_self (x j)]
  have B : partMass w v ≤ 1 := by
    refine pack v fun i hi j hj => ?_
    obtain ⟨il,ix⟩ := mem_filter.mp hi
    obtain ⟨jl,jx⟩ := mem_filter.mp hj
    dsimp [a] at ix jx
    rw [abs_lt]
    constructor <;> linarith [cross k hk i il,cross k hk j jl,neg_le_abs (x i),neg_le_abs (x j)]
  have cap : s ⊆ u ∩ v := by
    intro i hi
    have z := abs_le.mp (high i hi)
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨sub hi,z.1⟩,mem_filter.mpr ⟨sub hi,z.2⟩⟩
  have cup : l ⊆ u ∪ v := by
    intro i hi
    rcases le_total (-a) (x i) with m | m
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,m⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,m.trans (neg_le_self (abs_nonneg _))⟩)
  unfold partMass at *
  have eq : (∑ i ∈ u∪v, w i) + (∑ i ∈ u∩v, w i) = (∑ i ∈ u, w i) + ∑ i ∈ v, w i :=
    sum_union_inter
  linarith only [A,B,eq,
    sum_le_sum_of_subset_of_nonneg cap (fun i _ _ => p i),
    sum_le_sum_of_subset_of_nonneg cup (fun i _ _ => p i)]


theorem limit {x w : I → ℝ} {g : ℝ} (pack : Packed x w g) (p : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i ≤ 2) (q : I → ℝ) {B : ℝ} (pos : 0 ≤ B)
    (n : ∀ i, 0 ≤ q i) (single : ∀ i, q i ≤ B)
    (pair : ∀ i j, g ≤ |x i|+|x j| → q i+q j ≤ B) :
    ∑ i, w i*q i ≤ B := by
  let a := B/2
  let f i := max (q i-a) 0
  let v i := max (a-q i) 0
  have m (t : ℝ) (ht : 0 < t) (_ : t ≤ a) :
      above w f t ≤ (2-∑ i, w i) + above w v t := by
    let s := univ.filter (fun i => t ≤ f i)
    let l := univ.filter (fun i => ¬ t ≤ v i)
    have sub : s ⊆ l := by
      intro i hi
      have h := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp only [f,v,le_max_iff] at h ⊢
      rcases h with u|u <;> push Not <;> constructor <;> linarith
    have h : partMass w s + partMass w l ≤ 2 := by
      rcases s.eq_empty_or_nonempty with e|e
      · rw [e,partMass,sum_empty,zero_add]
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ l) (fun i _ _ => p i)).trans total
      refine twice pack p s l sub ?_ e
      intro i hi j hj
      have u := (mem_filter.mp hi).2
      have z := (mem_filter.mp hj).2
      simp only [f,v,a,le_max_iff] at u z
      by_contra! k
      have b := pair i j k
      exact z (Or.inl (by rcases u with u|u <;> linarith))
    have z : above w v t + partMass w l = ∑ i, w i :=
      sum_filter_add_sum_filter_not univ (fun i => t ≤ v i) w
    change partMass w s ≤ _
    linarith
  have h := compare_layers w f v p (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
    a (by dsimp [a];linarith) m
  have e (i : I) : w i * min (f i) a =
      w i * q i - w i*a + w i * min (v i) a := by
    have aa : 0 ≤ a := by dsimp [a];linarith
    have hi := single i
    have lo := n i
    have k : B = a+a := by unfold a;ring
    unfold f v
    rcases le_total (q i) a with u|u
    · rw [max_eq_right (by linarith : q i-a ≤ 0), max_eq_left (by linarith : 0 ≤ a-q i),
        min_eq_left aa,min_eq_left (by linarith : a-q i ≤ a)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ q i-a), max_eq_right (by linarith : a-q i ≤ 0),
        min_eq_left (by linarith : q i-a ≤ a),min_eq_left aa]
      ring
  simp_rw [e] at h
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul] at h
  linarith only [h,show B = 2*a by unfold a;ring]

theorem limited {x w : I → ℝ} {g : ℝ} (pack : Packed x w g) (p : ∀ i, 0 ≤ w i)
    (q : I → ℝ) {B : ℝ} (pos : 0 ≤ B)
    (total : ∑ i with 0 < q i, w i ≤ 2)
    (n : ∀ i, 0 ≤ q i) (single : ∀ i, q i ≤ B)
    (pair : ∀ i j, g ≤ |x i|+|x j| → q i+q j ≤ B) :
    ∑ i, w i*q i ≤ B := by
  let b i := if 0 < q i then w i else 0
  have a : Packed x b g := by
    intro s h
    apply le_trans _ (pack s h)
    exact sum_le_sum fun i _ => by unfold b; split <;> simp [p i]
  have e (i) : w i*q i = b i*q i := by
    unfold b
    split
    · rfl
    · next h => rw [(n i).antisymm (le_of_not_gt h) |>.symm]; simp
  simp_rw [e]
  exact limit a (fun i => by unfold b;split <;> simp [p i])
    (by simpa only [b,← sum_filter] using total) q pos n single pair

end
end ModularTime.Mixed
