import ClockFlow.Projection
import ClockFlow.Timeline

/-! Replacing a single gate has a single, position-independent relative
action when pulled back into the original input frame. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset
variable {P V G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {U W : P → G ≃ₗᵢ[ℂ] G} {i : P} {l : List P}

def frame (U : P → G ≃ₗᵢ[ℂ] G) : List P → G ≃ₗᵢ[ℂ] G
  | [] => LinearIsometryEquiv.refl ℂ G
  | i :: t => (U i).trans (frame U t)

theorem frame_eq (U : P → G ≃ₗᵢ[ℂ] G) (l : List P) (u : G) :
    frame U l u = history U l u := by
  induction l generalizing u with
  | nil => rfl
  | cons i t ih => exact ih _

theorem skip_change (agree : ∀ j, j ≠ i → W j = U j) (h : i ∉ l) (u : G) :
    history W l u = history U l u := by
  induction l generalizing u with
  | nil => rfl
  | cons j l ih =>
    have a : j ≠ i := fun e => h (by simp [e])
    have b : i ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    change history W l (W j u) = history U l (U j u)
    rw [agree _ a,ih b]

variable [DecidableEq V] {L : Law V} {E : P → Bond V} {o v : V} {D : P → Finset V}

def relative (U W : P → G ≃ₗᵢ[ℂ] G) (s : List P) (i : P) : G ≃ₗᵢ[ℂ] G :=
  ((frame U s).trans (W i)).trans ((frame U s).trans (U i)).symm

theorem relative_eq (U W : P → G ≃ₗᵢ[ℂ] G) (s : List P) (i : P) (u : G) :
    U i (history U s (relative U W s i u)) = W i (history U s u) := by
  rw [← frame_eq,← frame_eq]
  exact ((frame U s).trans (U i)).apply_symm_apply _

theorem Word.replacement (h : Family L E o D) {s : List P} (parent : Word D (E i).a s)
    (agree : ∀ j, j ≠ i → W j = U j) (word : Word D v l) (u : G) :
    (frame U l).symm (history W l u) = if v ∈ D i then relative U W s i u else u := by
  apply (frame U l).injective
  rw [LinearIsometryEquiv.apply_symm_apply,frame_eq]
  by_cases reached : v ∈ D i
  · rw [if_pos reached]
    have incl : s ++ [i] ⊆ l := by
      intro j m
      apply (word.covers j).mpr
      rcases List.mem_append.mp m with a|a
      · exact (h.parent.mp ((parent.covers j).mp a)).1 reached
      rw [List.mem_singleton.mp a]
      exact reached
    obtain ⟨t,rfl⟩ := (parent.finish h).prefix word h incl
    have skip : i ∉ t := by
      have a := (List.nodup_append.mp word.nd).2.2
      exact fun hi => a i (show i ∈ s ++ [i] by simp) i hi rfl
    have start : i ∉ s := fun a => h.tail _ ((parent.covers i).mp a)
    have cat (Y : P → G ≃ₗᵢ[ℂ] G) (x : G) :
        history Y (s ++ [i] ++ t) x = history Y t (Y i (history Y s x)) := by
      unfold history
      rw [run_append,run_append]
      rfl
    rw [cat,cat,skip_change agree skip,skip_change agree start,relative_eq]
  rw [if_neg reached]
  exact skip_change agree (fun a => reached ((word.covers i).mp a)) _

end ClockFlow.Bonds
