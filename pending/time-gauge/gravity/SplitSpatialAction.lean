import SplitSpatialSymbol

/-! # Translation columns stabilize on each finite polynomial input -/
noncomputable section
namespace ADM.SplitWick.Domain.Spatial
open TorusSpace SplitADM Grid Wave
open Wave.Cube (Frequency)
open MvPolynomial (X pderiv coeff)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def coupling (Y : Vec R) (a b : Mode) : Op Frequency Slot :=
  (transport Y a b : ℂ) • Complex.I • transfer a b

def block (T : Finset Frequency) : Finset (Mode × Mode) :=
  (T ×ˢ Finset.univ) ×ˢ (T ×ˢ Finset.univ)

def restricted (Y : Vec R) (T : Finset Frequency) : Op Frequency Slot :=
  ∑ ab ∈ block T, coupling Y ab.1 ab.2

private theorem to_global (T : Finset Frequency) (F : Mode → Op Frequency Slot) :
    (∑ a : Idx T, F (globalMode a)) = ∑ a ∈ T ×ˢ Finset.univ, F a := by
  rw [Fintype.sum_prod_type,Finset.sum_product]
  exact Finset.sum_attach T (fun k => ∑ i, F (k,i))

theorem restricted_sum (Y : Vec R) (T : Finset Frequency) :
    restricted Y T =
      ∑ a : Idx T, ∑ b : Idx T, coupling Y (globalMode a) (globalMode b) := by
  rw [restricted,block,Finset.sum_product]
  symm
  rw [to_global T (fun a => ∑ b : Idx T, coupling Y a (globalMode b))]
  exact Finset.sum_congr rfl fun a _ => to_global T (coupling Y a)

variable {Y : Vec R} {B : NormalForm}

theorem Translation.symbol (h : Translation Y) (T : Finset Frequency) :
    HasSymbol (restricted Y T) (Wave.substitute Cube.scale T (polynomial Y T)) := by
  rw [h.substitute,restricted_sum]
  apply HasSymbol.sum
  intro a _
  apply HasSymbol.sum
  intro b _
  exact ((transfer_symbol _ _).smul Complex.I).smul _

theorem Translation.basis (h : Translation Y) (hB : Encodes Cube.scale (shiftData Y) B)
    (T : Finset Frequency) (n m : Occupation) (hn : Covers T n) (hm : Covers T m) :
    B (basis n) (basis m) = gram (basis n) (restricted Y T (basis m)) := by
  rw [reads hB T n m hn hm,extract_apply,h.symbol]

theorem Translation.restricted_eq (h : Translation Y)
    (hB : Encodes Cube.scale (shiftData Y) B) (T : Finset Frequency) (u v : States)
    (hu : ∀ n ∈ u.support, Covers T n) (hv : ∀ m ∈ v.support, Covers T m) :
    B u v = gram u (restricted Y T v) := by
  have es : ∀ (S : Finset Occupation) (f : Occupation → States) (g : States),
      gram (∑ n ∈ S, f n) g = ∑ n ∈ S, gram (f n) g := by
    intro S f g
    induction S using Finset.induction_on with
    | empty => simp [gram]
    | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,gram_add_left,ih]
  have er : ∀ (S : Finset Occupation) (f : Occupation → States) (g : States),
      gram g (∑ n ∈ S, f n) = ∑ n ∈ S, gram g (f n) := by
    intro S f g
    rw [←gram_symm,es,map_sum]
    exact Finset.sum_congr rfl fun _ _ => gram_symm _ _
  rw [u.as_sum,map_sum,LinearMap.sum_apply,es]
  apply Finset.sum_congr rfl
  intro n hn
  rw [monomial_basis,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,gram_smul_left]
  congr 1
  rw [v.as_sum,map_sum,map_sum,er]
  apply Finset.sum_congr rfl
  intro m hm
  rw [monomial_basis,map_smul,map_smul,smul_eq_mul,gram_smul_right,h.basis hB T n m (hu n hn) (hv m hm)]

def window (v : States) : Finset Frequency :=
  let K := external v.support
  K ∪ K.biUnion (fun k => Finset.univ.image (flip k))

theorem window_covers (v : States) (n : Occupation) (hn : n ∈ v.support) :
    Covers (window v) n := by
  intro k hk
  exact external_covers hn k (fun h => hk (Finset.mem_union_left _ h))

theorem Translation.outside (h : Translation Y) (v : States) (a b : Mode)
    (hout : (a,b) ∉ block (window v)) : coupling Y a b v = 0 := by
  by_cases hb : b.1 ∈ external v.support
  · have ha : ∀ i, a.1 ≠ flip b.1 i := by
      intro i he
      apply hout
      have hw : a.1 ∈ window v := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨b.1,hb,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,he.symm⟩⟩)
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hw,Finset.mem_univ _⟩,
        Finset.mem_product.mpr ⟨Finset.mem_union_left _ hb,Finset.mem_univ _⟩⟩
    rw [coupling,h.sparse ha,Complex.ofReal_zero,zero_smul,LinearMap.zero_apply]
  have hd : pderiv b v = 0 := by
    rw [v.as_sum,map_sum]
    apply Finset.sum_eq_zero
    intro m hm
    have he : m b = 0 := external_covers hm b.1 hb b.2
    rw [monomial_basis,Derivation.map_smul,Grid.basis,Derivation.map_smul,partial_number,he,
      Nat.cast_zero,zero_smul,smul_zero,smul_zero]
  rw [coupling,LinearMap.smul_apply,LinearMap.smul_apply,transfer_apply,hd,mul_zero,
    smul_zero,smul_zero]

def action (Y : Vec R) (v : States) : States := restricted Y (window v) v

theorem Translation.stable (h : Translation Y) (v : States) {T : Finset Frequency}
    (ht : window v ⊆ T) : restricted Y T v = action Y v := by
  rw [action,restricted,restricted,LinearMap.sum_apply,LinearMap.sum_apply]
  symm
  apply Finset.sum_subset
  · exact Finset.product_subset_product (Finset.product_subset_product ht (Finset.Subset.refl _))
      (Finset.product_subset_product ht (Finset.Subset.refl _))
  rintro ⟨a,b⟩ _ hout
  exact h.outside v a b hout

theorem Translation.acts (h : Translation Y) (hB : Encodes Cube.scale (shiftData Y) B)
    (u v : States) : B u v = gram u (action Y v) := by
  let T := window u ∪ window v
  have hu (n : Occupation) (hn : n ∈ u.support) : Covers T n := fun k hk =>
    window_covers u n hn k (fun h => hk (Finset.mem_union_left _ h))
  have hv (m : Occupation) (hm : m ∈ v.support) : Covers T m := fun k hk =>
    window_covers v m hm k (fun h => hk (Finset.mem_union_right _ h))
  rw [h.restricted_eq hB T u v hu hv,h.stable v (show window v ⊆ T from Finset.subset_union_right)]

#print axioms restricted_sum
#print axioms Translation.symbol
#print axioms Translation.basis
#print axioms Translation.restricted_eq
#print axioms window_covers
#print axioms Translation.outside
#print axioms Translation.stable
#print axioms Translation.acts
end ADM.SplitWick.Domain.Spatial
