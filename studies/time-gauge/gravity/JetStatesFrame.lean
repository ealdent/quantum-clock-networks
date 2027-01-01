import HalfFockFrame

/-! # Finite frames adapted to arbitrary smooth profiles -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace HalfFock
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 830000

def replay : List R → R → R
  | [], _ => 0
  | e::es, f => avg (f*e) • e + replay es f

theorem replay_linear (es : List R) (f g : R) (t : ℝ) :
    replay es (f+t • g) = replay es f + t • replay es g := by
  induction es with
  | nil => simp [replay]
  | cons e es ih =>
    rw [replay,replay,replay,ih,add_mul,smul_mul_assoc,map_add,map_smul,add_smul,
      smul_add,smul_eq_mul,mul_smul]
    abel

structure Frame where
  V : Set R
  projects : Projects V
  origin : (0 : R) ∈ V
  terms : List R
  fixes : ∀ f ∈ V, replay terms f = f
  kills : ∀ u, Orth V u → replay terms u = 0

namespace Frame

def start : Frame where
  V := {0}
  projects f := by
    refine ⟨0,rfl,?_⟩
    rintro h rfl
    rw [B_symm,B_zero]
  origin := rfl
  terms := []
  fixes := by rintro f rfl; rfl
  kills _ _ := rfl

variable (a : Frame) {u : R}

def extend (n : Orth a.V u) (h : B u u = 1) : Frame where
  V := enlarge a.V u
  projects := a.projects.extend n h
  origin := enlarge_subset _ _ a.origin
  terms := u::a.terms
  fixes := by
    rintro _ ⟨f,hf,t,rfl⟩
    have e : avg (f*u) = 0 := Complex.ofReal_eq_zero.mp (n f hf)
    have j : avg (u*u) = 1 := Complex.ofReal_eq_one.mp h
    rw [replay,replay_linear,a.fixes f hf,a.kills u n,smul_zero,add_zero,
      add_mul,smul_mul_assoc,map_add,map_smul,e,j,zero_add,smul_eq_mul,mul_one,add_comm]
  kills := by
    intro w hw
    have hu : u ∈ enlarge a.V u := by
      exact ⟨0,a.origin,1,by rw [one_smul,zero_add]⟩
    have e : avg (w*u) = 0 := Complex.ofReal_eq_zero.mp ((B_symm w u).trans (hw u hu))
    rw [replay,e,zero_smul,zero_add,a.kills w (fun f hf => hw f (enlarge_subset _ _ hf))]

theorem adjoin (f : R) : ∃ b : Frame, a.V ⊆ b.V ∧ f ∈ b.V := by
  by_cases hf : f ∈ a.V
  · exact ⟨a,Set.Subset.rfl,hf⟩
  obtain ⟨u,hu,he,hf⟩ := a.projects.new_axis hf
  exact ⟨a.extend hu he,enlarge_subset _ _,hf⟩

theorem contains (fs : List R) : ∃ a : Frame, ∀ f ∈ fs, f ∈ a.V := by
  induction fs with
  | nil => exact ⟨start,by simp⟩
  | cons f fs ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,h,k⟩ := a.adjoin f
    refine ⟨b,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|h'
    · exact k
    · exact h (ha g h')

end Frame

def Covers (es fs : List R) : Prop := ∀ f ∈ fs, replay es f = f

theorem covers (fs : List R) : ∃ es, Covers es fs := by
  obtain ⟨a,ha⟩ := Frame.contains fs
  exact ⟨a.terms,fun f h => a.fixes f (ha f h)⟩

theorem Covers.split {es fs gs : List R} (h : Covers es (fs++gs)) :
    Covers es fs ∧ Covers es gs :=
  ⟨fun f hf => h f (List.mem_append_left _ hf),fun g hg => h g (List.mem_append_right _ hg)⟩

#print axioms replay_linear
#print axioms Frame.extend
#print axioms covers
end ADM.Quantum.JetStates
