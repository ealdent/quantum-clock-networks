import ResponseFiltered

/-! # A filtration that controls arbitrarily many fixed commutators -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

/-- Each term pays for every metric derivative still available.
An exponent d contributes exp(−d t). -/
inductive Error (δ : ℝ) : (ℝ → Op) → Prop
  | term {n : ℕ} {A : Op} (d : ℝ) (ha : Degree n A)
      (hd : δ + 2/3*n ≤ d) : Error δ (fun t => ex (-d*t) • A)
  | zero : Error δ (fun _ => 0)
  | add {f g} (hf : Error δ f) (hg : Error δ g) : Error δ (fun t => f t + g t)

variable {δ : ℝ} {f g : ℝ → Op} {u : Interaction} {κ b d : ℝ}

theorem Error.scale (e : Error δ f) (c : ℂ) : Error δ (fun t => c • f t) := by
  induction e with
  | term d h hd =>
    simp only [smul_comm c (ex _)]
    exact term d (h.smul c) hd
  | zero => simpa only [smul_zero] using Error.zero (δ := δ)
  | add _ _ h k =>
    simp only [smul_add]
    exact h.add k

theorem product_ex (x y t : ℝ) : ex (x*t) * ex (y*t) = ex ((x+y)*t) := by
  rw [ex_add,add_mul]

theorem moving (s d t : ℝ) (A B : Op) :
    br (ex (s*t) • A) (ex (-d*t) • B) = ex (-(d-s)*t) • br A B := by
  rw [left_smul,right_smul,smul_smul,product_ex,show s + -d = -(d-s) by ring]

theorem Error.regular {A : Op} {s : ℝ} (e : Error δ f) (h : Degree 0 A) (hs : s ≤ 0) :
    Error δ (fun t => br (ex (s*t) • A) (f t)) := by
  induction e with
  | term d hA hd =>
    simp only [moving]
    exact term (d-s) (hA.preserve h) (by linarith)
  | zero => simp only [right_zero]; exact zero
  | add _ _ h k =>
    simp only [right_add]
    exact h.add k

theorem Error.stay {A : Op} (e : Error δ f) (h : Degree 0 A) :
    Error δ (fun t => br A (f t)) := by
  simpa only [zero_mul,ex_zero,one_smul] using e.regular h (le_refl 0)

theorem Error.second (e : Error δ f) (d : ℝ) (r : R) :
    Error δ (fun t => br (ex (-2*t) • remnant d r) (f t)) := by
  induction e with
  | term q hA hd =>
    simp only [moving]
    exact term (q- -2) (hA.second (remnant_second d r)) (by rw [Nat.cast_succ]; linarith)
  | zero => simp only [right_zero]; exact zero
  | add _ _ h k =>
    simp only [right_add]
    exact h.add k

theorem Error.singular (e : Error δ f) (r : R) :
    Error δ (fun t => br (ex (2/3*t) • mult (curve r)) (f t)) := by
  induction e with
  | @term n A q hA hd =>
    cases n with
    | zero =>
      have e := (order_step hA 0 0 0 r).2.2.2.2 rfl
      simp only [left_smul,right_smul,e,smul_zero]
      exact zero
    | succ n =>
      simp only [moving]
      rw [Nat.cast_succ] at hd
      exact term (q-2/3) (hA.lower (curve_geom r)) (by linarith)
  | zero => simp only [right_zero]; exact zero
  | add _ _ h k =>
    simp only [right_add]
    exact h.add k

theorem Error.action (e : Error δ f) (h : Model u κ b d) (r : R) :
    Error δ (fun t => br (scaled t u 0 r) (f t)) := by
  simp only [critical_eq h,left_add]
  have v : Error δ (fun t => br (ex (-t) • cubic b r) (f t)) := by
    simpa only [neg_one_mul] using e.regular (cubic_preserves b r) (show (-1:ℝ) ≤ 0 by norm_num)
  exact ((((e.singular r).add (e.stay (core_preserves κ r))).add v).add
    (e.regular (.multiplier _) (by norm_num : (-4/3:ℝ) ≤ 0))).add (e.second d r)

#print axioms Error.regular
#print axioms Error.second
#print axioms Error.singular
#print axioms Error.action

end ADM.Quantum.Response
