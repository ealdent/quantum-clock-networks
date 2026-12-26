import Formal.RingSixMinor

/-!
The two layouts 02,03,25 and 02,03,35 have the same four active
blocks up to relabeling. Only the pairing of satellite inputs differs.
-/
noncomputable section
namespace RingSix

def bridge {k : Type*} [Field k] (L R : D → M k) (U V : Bend k) : Table k :=
  fun t s h a b => dot (L s a) (act (mm (U t h.1) (V s h.2)) (R t b))

def parallel (P Q : M ℂ) : Table ℂ := fun _ _ h a b => P h.1 h.2 * Q a b

theorem bridge_sep {k : Type*} [Field k] (L R : D → M k) (U V : Bend k) :
    let F := bridge L R U V
    det (F 0 0 (0,0)) * det (F 1 1 (1,1)) =
      det (F 0 1 (0,1)) * det (F 1 0 (1,0)) := by
  dsimp only
  unfold bridge
  simp only [det_bil,det_mm]
  ring

theorem no_bridge {L R : D → M K} {U V : Bend K} {e : K}
    (p : Peaks e (bridge L R U V)) : False := p.no_cross (bridge_sep L R U V)

variable {L R : D → M ℂ} {U V : Bend ℂ} {P Q : M ℂ}

theorem full_bridge (p : Exceptions (bridge L R U V) P Q) : False :=
  p.no_factor (bridge_sep L R U V)

theorem bridge_low (p : Full P) (q : Full Q)
    (d : UniformExcept (bridge L R U V) (parallel P Q)) : det P = 0 ∧ det Q = 0 := by
  let T : D → D → M ℂ := fun x a y b => bridge L R U V 0 0 (x,y) a b
  apply changed_tensor (T := T) p q _ (d.2 0)
  · intro x a y b h
    apply d.1 0 0 (x,y) a b
    exact fun z => h ⟨congrArg Prod.fst z.2.1,z.2.2.1,congrArg Prod.snd z.2.1,z.2.2.2⟩
  refine ⟨fun x a => act (trn (U 0 x)) (L 0 a),fun y b => act (V 0 y) (R 0 b),?_⟩
  intro x a y b
  simp only [T,bridge,act_mm]
  rw [transpose,dot_comm]

theorem full_parallel (p : Full P) (q : Full Q)
    (d : UniformExcept (bridge L R U V) (parallel P Q)) : False := by
  obtain ⟨x,y⟩ := bridge_low p q d
  let A : M ℂ := fun i a => P i 0 * Q a 0
  let B : M ℂ := fun j b => (P 0 j/P 0 0) * (Q 0 b/Q 0 0)
  have e : parallel P Q = product A B := by
    funext i j h a b
    simp only [parallel,product,A,B]
    have u := separated x h.1 0 h.2 0
    have v := separated y a 0 b 0
    have p0 := p 0 0
    have q0 := q 0 0
    field_simp
    linear_combination Q a b*Q 0 0*u + P h.1 0*P 0 h.2*v
  rw [e] at d
  exact full_bridge (P := A) (Q := B)
    ⟨fun _ _ => mul_ne_zero (p _ _) (q _ _),
      fun _ _ => mul_ne_zero (div_ne_zero (p _ _) (p _ _)) (div_ne_zero (q _ _) (q _ _)),d⟩

end RingSix
