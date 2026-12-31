import ScalarWardSwap

/-! # Four-slot Ward tests made exclusively on commutator outputs -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Commutator
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


variable {A : Scheme E}

def vector (A : Scheme E) (n : ℕ) (f g h l : R) := (A n).bracket f g ((A n).word [h,l])

def pair (A : Scheme E) (f : R) : PairNet E := fun n =>
  LinearMap.mk₂ ℝ (fun g k => vector A n g f f k)
    (by intros; simp [vector,Stage.word,Stage.bracket_apply]; abel)
    (by intros; simp [vector,Stage.word,Stage.bracket_apply,smul_sub])
    (by intros; simp [vector,Stage.word])
    (by intros; simp [vector,Stage.word])

theorem quadratic (A : Scheme E) (g : R) : Quadratic (fun f n => pair A f n g) := by
  intro f u k n
  change vector A n g (f+u) (f+u) k + vector A n g (f-u) (f-u) k =
    (vector A n g f f k + vector A n g f f k) + (vector A n g u u k + vector A n g u u k)
  simp only [vector,Stage.word,Stage.bracket_apply,map_add,map_sub,LinearMap.add_apply,
    LinearMap.sub_apply]
  abel

def variation (A : Scheme E) (n : ℕ) (X : Drift) (f : Fin 4 → R) :=
  ∑ i, out A 2 n (Function.update f i (act X (f i)))

def Ward (A : Scheme E) : Prop :=
  ∀ (X : Drift) (f g : Fin 4 → R), Tendsto (fun n =>
    ⟪variation A n X f, out A 2 n g⟫_ℝ + ⟪out A 2 n f, variation A n X g⟫_ℝ)
      atTop (𝓝 0)

theorem variation_axis (A : Scheme E) (n : ℕ) (u : R) (f : Fin 4 → R) :
    response (fun _ => 0) u (out A 2 n) f = variation A n (u • axis 0) f := by
  simp only [response,zero_smul,add_zero,variation,Depth.along]

theorem Ward.tracks (hw : Ward A) : Depth.Tracks 1 (out A 2) := by
  intro u f g _ _
  simp only [variation_axis]
  exact hw (u • axis 0) f g

theorem Ward.diag (hw : Ward A) (X : Drift) (f : Fin 4 → R) :
    Tendsto (fun n => ⟪variation A n X f,out A 2 n f⟫_ℝ) atTop (𝓝 0) := by
  have h := (hw X f f).div_const 2
  rw [zero_div] at h
  apply h.congr'
  filter_upwards with n
  rw [real_inner_comm (out A 2 n f)]
  ring

theorem out_vec (A : Scheme E) (n : ℕ) (v : Fin 4 → R) :
    out A 2 n v = vector A n (v 0) (v 1) (v 2) (v 3) := by
  rw [out_apply]
  simp only [rest,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem change_vec (A : Scheme E) (n : ℕ) (X : Drift) (v : Fin 4 → R) :
    variation A n X v =
      vector A n (act X (v 0)) (v 1) (v 2) (v 3) +
      (vector A n (v 0) (act X (v 1)) (v 2) (v 3) +
        (vector A n (v 0) (v 1) (act X (v 2)) (v 3) +
          vector A n (v 0) (v 1) (v 2) (act X (v 3)))) := by
  unfold variation
  rw [show ∑ i, out A 2 n (Function.update v i (act X (v i))) =
    out A 2 n (Function.update v 0 (act X (v 0))) +
      (out A 2 n (Function.update v 1 (act X (v 1))) +
      (out A 2 n (Function.update v 2 (act X (v 2))) +
        out A 2 n (Function.update v 3 (act X (v 3))))) by
      simp [Fin.sum_univ_succ]]
  simp [out_vec,Function.update,Fin.ext_iff]

theorem Ward.repeated (hw : Ward A) : Repeated (pair A) := by
  refine ⟨quadratic A,?_⟩
  intro f g X hf hg p k
  have e := hw.diag (p • X) ![g,f,f,k]
  change Tendsto (fun n => ⟪vector A n g f f (p*act X k),vector A n g f f k⟫_ℝ) _ _
  simpa [change_vec,out_vec,act_smul,hf,hg,vector,Stage.bracket_apply,Stage.word] using e

theorem Ward.swap (hw : Ward A) (f g h k : R) :
    Fades (fun n => vector A n f g h k + vector A n f h g k) := by
  have hh := ((hw.repeated.vanish (g+h) f k).sub
    (hw.repeated.vanish g f k)).sub (hw.repeated.vanish h f k)
  change Fades (fun n => vector A n f (g+h) (g+h) k - vector A n f g g k -
    vector A n f h h k) at hh
  convert hh using 1
  funext n
  simp only [vector,Stage.word,Stage.bracket_apply,map_add,LinearMap.add_apply]
  abel

#print axioms Ward.swap
#print axioms Ward.tracks
end ADM.Quantum.ScalarWard.Commutator
