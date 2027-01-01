import TorusMixPolar

/-! # Every finite two-polarization regulator with two nonparallel rays has an omitted sum -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (Evolution window)

open TensorForm (Ray forward_ne)
open EinsteinVertex.Collinear (direction forward_sum)
open LatticeTT (Lattice)

variable {S T : Finset Site} {p q : Ray} {s r c : ℝ}

def together (p q : Ray) : Ray := ⟨p.val + q.val,forward_sum p.property q.property⟩

def normal (p q : Ray) : Vec ℝ := wedge (direction p.val) (direction q.val)

def Independent (p q : Ray) : Prop := normal p q ≠ 0

def HasRay (S : Finset Site) (p : Ray) : Prop := ∀ i : Fin 2, (p,i) ∈ S

def Skips (S : Finset Site) (p : Ray) : Prop := ∀ i : Fin 2, (p,i) ∉ S

def Saturated (S : Finset Site) : Prop := ∀ i ∈ S, HasRay S i.1

theorem sum_direction (p q : Ray) :
    direction (together p q).val = direction p.val + direction q.val := real_add _ _

theorem Independent.different (h : Independent p q) : p ≠ q := by
  rintro rfl
  exact h (wedge_self _)

theorem Independent.next (h : Independent p q) : Independent p (together p q) := by
  rw [Independent,normal,sum_direction,wedge_add]
  exact h

theorem direction_pos (p : Ray) : 0 < dot (direction p.val) (direction p.val) := by
  apply dot_positive
  intro e
  apply forward_ne p.property
  funext i
  have hi := congrFun e i
  simp only [direction,Pi.zero_apply,Int.cast_eq_zero] at hi
  exact hi

/-- Maximize p·q over nonparallel rays. The sum is still nonparallel
but has a strictly larger value of this linear functional. -/
theorem omitted_sum (h : Saturated S) (hq : HasRay S q) (hi : Independent p q) :
    ∃ w : Ray, HasRay S w ∧ Independent p w ∧ Skips S (together p w) := by
  classical
  let B := S.filter (fun i => Independent p i.1)
  have hb : B.Nonempty := ⟨(q,0),Finset.mem_filter.mpr ⟨hq 0,hi⟩⟩
  obtain ⟨i,hb',hmax⟩ := Finset.exists_max_image B
    (fun i => dot (direction p.val) (direction i.1.val)) hb
  obtain ⟨hi',hn⟩ := Finset.mem_filter.mp hb'
  refine ⟨i.1,h i hi',hn,?_⟩
  intro j hj
  have hh := hmax (together p i.1,j) (Finset.mem_filter.mpr ⟨hj,hn.next⟩)
  change dot (direction p.val) (direction (together p i.1).val) ≤ _ at hh
  rw [sum_direction,dot_add] at hh
  exact (lt_add_of_pos_left _ (direction_pos p)).not_ge hh

def enlarge (S : Finset Site) (r : Ray) : Finset Site :=
  S ∪ ({r} : Finset Ray) ×ˢ Finset.univ

theorem subset_enlarge (S : Finset Site) (r : Ray) : S ⊆ enlarge S r :=
  Finset.subset_union_left

theorem has_enlarge (S : Finset Site) (r : Ray) : HasRay (enlarge S r) r := by
  intro i
  exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
    Finset.mem_univ _⟩)

theorem card_enlarge {r : Ray} (h : Skips S r) :
    (enlarge S r).card = S.card + 2 := by
  have hd : Disjoint S (({r} : Finset Ray) ×ˢ (Finset.univ : Finset (Fin 2))) := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨p,i⟩ hp hq
    have he : p = r := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
    exact h i (by subst p; exact hp)
  rw [enlarge,Finset.card_union_of_disjoint hd]
  simp

#print axioms omitted_sum
#print axioms card_enlarge
end ADM.Quantum.TorusModuli.Mix
