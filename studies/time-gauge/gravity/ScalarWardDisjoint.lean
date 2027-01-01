import ScalarWardVolume

/-! # Locality of adjacent slots within one leading word -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000


theorem mul_zero_of_disjoint {f g : R}
    (h : Disjoint (tsupport fun x => eval x f) (tsupport fun x => eval x g)) :
    f*g = 0 := by
  apply eval_ext
  intro x
  rw [map_mul,map_zero,mul_eq_zero]
  by_contra! hn
  exact Set.disjoint_left.mp h (subset_tsupport _ hn.1) (subset_tsupport _ hn.2)

theorem kill {f g : R} (h : f*g = 0) (i : Axis) : f*grad g i = 0 := by
  have e := congrArg (chart.d i) h
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_zero] at e
  have h' : f * (f * chart.d i g) = 0 := by
    rw [eq_neg_of_add_eq_zero_left e,show f * -(g * chart.d i f) = -(f*g) * chart.d i f by ring,h,neg_zero,zero_mul]
  apply eval_ext
  intro x
  rw [grad_at,map_mul,map_zero]
  have H := congrArg (eval x) h'
  rw [map_mul,map_mul,map_zero] at H
  rcases mul_eq_zero.mp H with hf | hf
  · rw [hf,zero_mul]
  · exact hf

theorem zero_pair {f g : R} (h : f*g = 0) (x : Point) :
    (∀ i, eval x (grad f i) = 0) ∨ (∀ i, eval x (grad g i) = 0) := by
  by_cases he : ∀ i, eval x (grad f i) = 0
  · exact Or.inl he
  push_neg at he
  obtain ⟨i,hi⟩ := he
  have e : grad f i*g = 0 := by
    rw [mul_comm]
    exact kill ((mul_comm _ _).trans h) i
  right
  intro j
  have h' := congrArg (eval x) (kill e j)
  rw [map_mul,map_zero] at h'
  exact (mul_eq_zero.mp h').resolve_left hi

theorem first_zero {f g : R} (he : f*g=0) (h l : R) : vol f g h l = 0 := by
  unfold vol
  suffices H : dot (grad f) (Electric.cross (grad g) (l • grad h)) = 0 by rw [H,map_zero]
  apply eval_ext
  intro x
  rcases zero_pair he x with hf|hg
  · simp [dot,hf]
  · simp [dot,Electric.cross,hg]

theorem second_zero {g h : R} (he : g*h=0) (f l : R) : vol f g h l = 0 := by
  unfold vol
  suffices H : dot (grad f) (Electric.cross (grad g) (l • grad h)) = 0 by rw [H,map_zero]
  apply eval_ext
  intro x
  rcases zero_pair he x with hg|hh
  · simp [dot,Electric.cross,hg]
  · simp [dot,Electric.cross,hh]

theorem third_zero {h l : R} (he : h*l=0) (f g : R) : vol f g h l = 0 := by
  have e : l • grad h = 0 := by
    funext i
    exact kill ((mul_comm _ _).trans he) i
  rw [vol,e]
  simp [dot,Electric.cross]

theorem top_zero_val : top 0 = 0 := rfl

theorem padded_limit {f g : R} (he : f*g=0) (z w : List R) (hn : z.length+w.length ≤ 2) :
    Strong (fun n => (A n).word (z ++ f::g::w)) 0 := by
  by_cases h : z.length+w.length < 2
  · have hk : (z ++ f::g::w).length < 4 := by simp; omega
    exact (follows _ hk.le).short (by simp) hk
  have e : ∀ a b c d : R, vol a b c d = 0 →
      Strong (fun n => (A n).word [a,b,c,d]) 0 := by
    intro a b c d hv
    simpa only [hv,top_zero_val] using last_limit a b c d
  rcases z with _|⟨a,_|⟨b,_|⟨c,z⟩⟩⟩ <;>
    rcases w with _|⟨i,_|⟨j,_|⟨k,w⟩⟩⟩ <;>
    simp only [List.length_nil,List.length_cons] at hn h <;> try omega
  · exact e f g i j (first_zero he i j)
  · exact e a f g i (second_zero he a i)
  · exact e a b f g (third_zero he a b)

theorem off_law {f g : R} (he : f*g=0) (z w : List R) (hn : z.length+w.length ≤ 2) :
    Strong (fun n => raw A z n ((A n).bracket f g ((A n).word w))) 0 := by
  have p := (padded_limit he z w hn).sub (padded_limit ((mul_comm _ _).trans he) z w hn)
  rw [sub_zero] at p
  change Strong (fun n => raw A z n ((A n).word (f::g::w) - (A n).word (g::f::w))) _
  simp only [map_sub,raw_word A]
  exact p

#print axioms padded_limit
#print axioms off_law
end ADM.Quantum.ScalarWard.Four
