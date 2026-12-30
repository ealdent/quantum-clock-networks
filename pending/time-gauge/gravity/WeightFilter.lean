import WeightLocality
import WeightCountUses

/-! # Finite elimination of nonzero local weights

If a linear identity in the atomic slots holds with every strictly
positive power of their weights, it holds at power zero. Only the
weights occurring in the given polynomial are needed. -/
noncomputable section
namespace Wheeler.Poly
set_option maxHeartbeats 870000
variable {L : Type} {G J : L → Prop} {p : Poly L}

theorem Uses.weaken (h : Uses G p) (e : ∀ a, G a → J a) : Uses J p := by
  induction p with
  | lit => trivial
  | atom => exact e _ h
  | add _ _ hf hg | mul _ _ hf hg => exact ⟨hf h.1,hg h.2⟩

theorem Uses.combine {K : L → Prop} (h : Uses G p) (j : Uses J p)
    (e : ∀ a, G a → J a → K a) : Uses K p := by
  induction p with
  | lit => trivial
  | atom => exact e _ h j
  | add _ _ hf hg | mul _ _ hf hg => exact ⟨hf h.1 j.1,hg h.2 j.2⟩

theorem frozen_agree (v : L → ℝ) {a b : L → ℝ} (h : Uses (fun i => a i = b i) p) :
    ev v (freeze a p) = ev v (freeze b p) := by
  induction p with
  | lit => rfl
  | atom => exact h
  | add _ _ hf hg | mul _ _ hf hg =>
    simp only [freeze_add,freeze_mul,ev_add,ev_mul,hf h.1,hg h.2]

theorem frozen_affine (v a b : L → ℝ) (c : ℝ) (f : Poly L) :
    ev v (freeze (fun i => a i - c*b i) f) =
    ev v (freeze a f) - c * ev v (freeze b f) := by
  induction f with
  | lit => simp
  | atom => rfl
  | add _ _ hf hg | mul _ _ hf hg =>
    simp only [freeze_add,freeze_mul,ev_add,ev_mul,hf,hg]
    ring

theorem frozen_zero (v : L → ℝ) (f : Poly L) : ev v (freeze (fun _ => 0) f) = 0 := by
  induction f <;> simp_all

theorem Uses.finite_weights (r : L → ℝ) (h : Uses (fun i => r i ≠ 0) p) :
    ∃ l : List ℝ, 0 ∉ l ∧ Uses (fun i => r i ∈ l) p := by
  induction p with
  | lit => exact ⟨[],by simp,trivial⟩
  | atom a =>
    refine ⟨[r a],?_,List.mem_singleton_self _⟩
    change r a ≠ 0 at h
    simp [Ne.symm h]
  | add _ _ hf hg | mul _ _ hf hg =>
    obtain ⟨s,hs,fs⟩ := hf h.1
    obtain ⟨t,ht,gt⟩ := hg h.2
    refine ⟨s++t,by simp [hs,ht],?_,?_⟩
    · exact fs.weaken (fun _ he => List.mem_append_left _ he)
    · exact gt.weaken (fun _ he => List.mem_append_right _ he)

theorem eliminate (v r y : L → ℝ) (l : List ℝ) (hl : 0 ∉ l)
    (hu : Uses (fun i => y i = 0 ∨ r i ∈ l) p)
    (h : ∀ k : ℕ, ev v (freeze (fun i => r i ^ (k+1) * y i) p) = 0) :
    ev v (freeze y p) = 0 := by
  induction l generalizing y with
  | nil =>
    refine (frozen_agree v (b := fun _ => 0) (hu.weaken ?_)).trans (frozen_zero v p)
    exact fun i hi => hi.resolve_right List.not_mem_nil
  | cons c l ih =>
    simp only [List.mem_cons,not_or] at hl
    let z := fun i => r i * y i - c * y i
    have hu' : Uses (fun i => z i = 0 ∨ r i ∈ l) p := by
      apply hu.weaken
      intro i hi
      rcases hi with hi|hi
      · left
        simp [z,hi]
      · rw [List.mem_cons] at hi
        rcases hi with hi|hi
        · left
          simp [z,hi]
        · exact Or.inr hi
    have e : ev v (freeze z p) = 0 := by
      apply ih z hl.2 hu'
      intro k
      have eq : (fun i => r i ^ (k+1) * z i) =
          fun i => r i ^ (k+1+1)*y i - c * (r i ^ (k+1)*y i) := by
        funext i
        dsimp only [z]
        ring
      rw [eq,frozen_affine v (fun i => r i ^ (k+1+1)*y i)
        (fun i => r i ^ (k+1)*y i),h,h,mul_zero,sub_zero]
    have he := h 0
    simp only [zero_add,pow_one] at he
    rw [show z = (fun i => r i*y i - c*y i) from rfl,
      frozen_affine v (fun i => r i*y i) y,he,zero_sub,neg_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (Ne.symm hl.1)

#print axioms frozen_agree
#print axioms frozen_affine
#print axioms Uses.finite_weights
#print axioms eliminate
end Wheeler.Poly
