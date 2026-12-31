import JetWardLimitLocal

/-! # From localization in one variable to the full mixed layer -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 950000

variable {ι : Type} [DecidableEq ι]

theorem switch (o i j : ι) (h k : R) (J : Row ι) :
    diffRow o i h (diffRow o j k J) = diffRow o j k (diffRow o i h J) := by
  apply LinearMap.ext
  intro x
  change J ((slots o).gap j k ((slots o).gap i h x)) =
    J ((slots o).gap i h ((slots o).gap j k x))
  rw [Slots.gap_apply _ j,Slots.slide,Slots.slide,Slots.gap_apply _ j,map_sub ((slots o).gap i h)]

def Done (o : ι) (h : R) (J : Row ι) (n : ℕ) : Prop :=
  ∀ is : List ι, is.length = n → steps o h J is = 0

variable {o : ι} {h : R} {J : Row ι} {n : ℕ}

theorem Done.lower (hd : Done o h J (n+1)) (i : ι) : Done o h (diffRow o i h J) n := by
  intro is he
  have eq (js : List ι) : steps o h (diffRow o i h J) js = steps o h J (js ++ [i]) := by
    induction js with
    | nil => rfl
    | cons _ _ ih => rw [steps,List.cons_append,steps,ih]
  exact (eq is).trans (hd _ (by simp [he]))

theorem Done.keep (hd : Done o h J n) (i : ι) (k : R) : Done o h (diffRow o i k J) n := by
  intro is he
  have eq (js : List ι) : steps o h (diffRow o i k J) js = diffRow o i k (steps o h J js) := by
    induction js with
    | nil => rfl
    | cons j js ih => rw [steps,steps,ih,switch]
  rw [eq,hd is he]
  exact LinearMap.ext fun _ => rfl

theorem merge {x : Tensor ι} (hx : (slots o).Level n x) (a b : ℕ)
    (hn : a+b ≤ n) (hs : Done o s J a) (hc : Done o c J b) : J x = 0 := by
  induction hx generalizing a b J with
  | base x =>
    have hz : J = 0 := hs [] (by simp; omega)
    rw [hz,LinearMap.zero_apply]
  | zero => exact map_zero _
  | add _ _ ix iy => rw [map_add,ix _ _ hn hs hc,iy _ _ hn hs hc,add_zero]
  | smul _ _ ix => rw [map_smul,ix _ _ hn hs hc,smul_zero]
  | jump i h _ ix =>
    cases h with
    | sin =>
      cases a with
      | zero =>
        have hz : J = 0 := hs [] rfl
        rw [hz,LinearMap.zero_apply]
      | succ a => exact ix a b (by omega) (hs.lower i) (hc.keep i s)
    | cos =>
      cases b with
      | zero =>
        have hz : J = 0 := hc [] rfl
        rw [hz,LinearMap.zero_apply]
      | succ b => exact ix a b (by omega) (hs.keep i c) (hc.lower i)

theorem localized_layer {B : Form ι} {m : ℕ}
    (hc : ∀ y, Collar o (B.flip y)) (hm : ∀ y, Moderate m (B.flip y)) :
    (slots o).layer ((m+2)+(m+2)) ≤ LinearMap.ker B := by
  intro x hx
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro y
  exact merge (J:=B.flip y) hx (m+2) (m+2) le_rfl
    (fun _ he => (hm y).single (hc y) .sin _ he)
    (fun _ he => (hm y).single (hc y) .cos _ he)

#print axioms localized_layer
end ADM.Quantum.JetWard.Regulated
