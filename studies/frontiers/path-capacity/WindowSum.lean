import Frontiers.path_capacity.extensions.GaussianLoss
import Frontiers.path_capacity.extensions.GaussianTail
import Frontiers.path_capacity.extensions.ThirdLevel

/-! Use the two smallest absolute energies. Any third level incurs a strict deficit larger than the two possible tails. -/
namespace ClockStationary
open Real Finset
noncomputable section

variable {K I : Type} [Fintype K] (A : Dates K) (x : I → ℝ)

/-- A single date distribution must work for every difference. -/
def zeros : Prop :=
  ∀ i j, i ≠ j → x i ≠ x j ∧ A.zero (x i - x j)

theorem separated (h : zeros A x) (s : Finset I) : apart s x :=
  fun i _ j _ p => A.pair (h i j p).1 (h i j p).2

theorem three {a b c : I} (h : zeros A x) (s : Finset I)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : |x a| ≤ |x c|) (hb : |x b| ≤ |x c|)
    (p : ∀ i ∈ s, |x c| ≤ |x i|) :
    G (x a) + G (x b) + (∑ i ∈ s, G (x i)) < peak := by
  obtain ⟨n,u⟩ := h a b ab
  obtain ⟨d,v⟩ := h c b bc.symm
  obtain ⟨e,w⟩ := h c a ac.symm
  have z := tails s x (separated A x h s) (r := |x c|)
  rcases A.triple ha hb le_rfl n e.symm d.symm u v w with hr|⟨hr,g⟩
  · have q := A.repel ha hb le_rfl (by linarith) n u v w
    have t := two (by positivity : 0 ≤ 1/(12*|x c|))
      (by linarith : 1+1/(12*|x c|) ≤ |x a - x b|)
    exact lt_of_lt_of_le (add_lt_add_left ((z (by linarith) p).trans_lt (tail_close hr)) _) t
  have t := two (by norm_num : (0:ℝ) ≤ 1/3) (by linarith : 1+1/3 ≤ |x a - x b|)
  exact lt_of_lt_of_le (add_lt_add_left ((z hr p).trans_lt (tail_far hr)) _) t

/-- Sharp Gaussian sum. Saturation requires exactly two frequencies. -/
theorem gaussian [Fintype I] (h : zeros A x) :
    (∑ i, G (x i)) ≤ peak ∧ ((∑ i, G (x i)) = peak → Fintype.card I = 2) := by
  classical
  suffices (∑ i, G (x i)) < peak ∨
      ((∑ i, G (x i)) ≤ peak ∧ Fintype.card I = 2) by
    rcases this with u|⟨u,v⟩
    · exact ⟨u.le,fun k => (u.ne k).elim⟩
    exact ⟨u,fun _ => v⟩
  rcases (univ : Finset I).eq_empty_or_nonempty with k|k
  · left
    rw [k,sum_empty]
    unfold peak
    positivity
  obtain ⟨a,ha,ma⟩ := univ.exists_min_image (fun i => |x i|) k
  rw [← univ.add_sum_erase (fun i => G (x i)) ha]
  rcases (univ.erase a).eq_empty_or_nonempty with v|v
  · left
    rw [v,sum_empty,add_zero]
    exact alone _
  obtain ⟨b,hb,mb⟩ := (univ.erase a).exists_min_image (fun i => |x i|) v
  have ab := (mem_erase.mp hb).1.symm
  rw [← (univ.erase a).add_sum_erase _ hb,← add_assoc]
  rcases ((univ.erase a).erase b).eq_empty_or_nonempty with j|j
  · right
    rw [j,sum_empty,add_zero]
    constructor
    · have y := A.pair (h a b ab).1 (h a b ab).2
      simpa using two (s := 0) le_rfl (show 1+0 ≤ |x a - x b| by simpa)
    have l := card_erase_add_one ha
    have r := card_erase_add_one hb
    rw [j,card_empty] at r
    rw [r.symm,card_univ] at l
    exact l.symm
  obtain ⟨c,hc,mc⟩ := ((univ.erase a).erase b).exists_min_image (fun i => |x i|) j
  obtain ⟨bc,tc⟩ := mem_erase.mp hc
  exact .inl (three A x h _ ab (mem_erase.mp tc).1.symm bc.symm
    (ma c (mem_univ c)) (mb c tc) mc)

end
end ClockStationary
