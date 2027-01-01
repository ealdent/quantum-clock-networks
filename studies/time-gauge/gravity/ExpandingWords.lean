import ExpandingVacuum

/-! # Closing the large-volume limit under all fixed noncommutative polynomials -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

variable {δ : ℝ} {f g : ℝ → Op} {A B : Op}

theorem Tracks.sub (h : Tracks δ f A) (k : Tracks δ g B) :
    Tracks δ (fun t => f t - g t) (A - B) := by
  have e (U V : Op) : U - V - (A - B) = (U - A) - (V - B) := by abel
  unfold Tracks at *
  simp only [e]
  exact h.sub k

theorem Tracks.add (h : Tracks δ f A) (k : Tracks δ g B) :
    Tracks δ (fun t => f t + g t) (A + B) := by
  have e (U V : Op) : U + V - (A + B) = (U - A) + (V - B) := by abel
  unfold Tracks at *
  simp only [e]
  exact h.add k

theorem Tracks.scale (h : Tracks δ f A) (z : ℂ) :
    Tracks δ (fun t => z • f t) (z • A) := by
  have e (U : Op) : z • U - z • A = z • (U-A) := by module
  unfold Tracks at *
  simp only [e]
  exact h.scale z

theorem Tracks.bracket (h : Tracks δ f A) (k : Tracks δ g B) (hδ : 0 ≤ δ) :
    Tracks δ (fun t => br (f t) (g t)) (br A B) :=
  (h.mul k hδ).sub (k.mul h hδ)

theorem Reaches.unique (h : Reaches f A) (k : Reaches f B) : A = B :=
  LinearMap.ext fun p => Subtype.ext (funext fun z => tendsto_nhds_unique (h p z) (k p z))

inductive Expression where
  | normal (r : R)
  | fixed (A : Op)
  | product (P Q : Expression)
  | sum (P Q : Expression)
  | scale (z : ℂ) (P : Expression)

def Expression.run (H : R → Op) : Expression → Op
  | .normal r => H r
  | .fixed A => A
  | .product P Q => run H P * run H Q
  | .sum P Q => run H P + run H Q
  | .scale z P => z • run H P

theorem Expression.tracks {F : ℝ → R → Op} {H : R → Op} (hδ : 0 ≤ δ)
    (h : ∀ r, Tracks δ (fun t => F t r) (H r)) (P : Expression) :
    Tracks δ (fun t => P.run (F t)) (P.run H) := by
  induction P with
  | normal r => exact h r
  | fixed A => exact .const _ _
  | product P Q ih ik => exact ih.mul ik hδ
  | sum P Q ih ik => exact ih.add ik
  | scale z P ih => exact ih.scale z

theorem all_words {u : Interaction} {c a m Λ κ b d : ℝ} (h : Model u κ b d)
    (hc : Branch Λ c) (ha : a*c = -4) (hm : κ = m^2 + rateH c^2) (P : Expression) :
    Tracks (2/3) (fun t => P.run (dressed t c a m u Λ)) (P.run (limitNormal c m)) :=
  P.tracks (by norm_num) (dressed_limit h hc ha hm)

#print axioms Tracks.bracket
#print axioms Reaches.unique
#print axioms Expression.tracks
#print axioms all_words

end ADM.Quantum.Response
