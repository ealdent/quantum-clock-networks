import ScalarWardLevels

/-!
# Exact leading terms in the finite filtration

Test after every *algebraic* endomorphism of the common domain. The
convergence is proved from finite sums, without assuming continuity of
any generator or interchanging a generator with a weak limit.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000

def Strong (x : ℕ → V) (u : V) : Prop :=
  ∀ b : Module.End ℝ V, Tendsto (fun n => b (x n)) atTop (𝓝 (b u))

variable {x y : ℕ → V} {u v : V} {j : ℕ}

theorem Strong.const (u : V) : Strong (fun _ => u) u := fun _ => tendsto_const_nhds
theorem Strong.limit (h : Strong x u) : Tendsto x atTop (𝓝 u) := h 1
theorem Strong.apply (h : Strong x u) (b : Module.End ℝ V) :
    Strong (fun n => b (x n)) (b u) := fun c => h (c*b)
theorem Strong.add (h : Strong x u) (e : Strong y v) :
    Strong (fun n => x n+y n) (u+v) := by
  intro b
  simp only [map_add]
  exact (h b).add (e b)
theorem Strong.sub (h : Strong x u) (e : Strong y v) :
    Strong (fun n => x n-y n) (u-v) := by
  intro b
  simp only [map_sub]
  exact (h b).sub (e b)
theorem Strong.tiny (h : Strong x u) {m : ℕ} (hm : m ≠ 0) :
    Strong (fun n => δ n ^ m • x n) 0 := by
  intro b
  simpa only [map_smul,zero_pow hm,zero_smul,map_zero] using
    (δ_limit.pow m).smul (h b)

def scale (n : ℕ) : ℕ → ℝ
  | 1 => N n ^ 6
  | 2 => N n ^ 5
  | 3 => N n ^ 3
  | _ => 1

def rise : ℕ → R →ₗ[ℝ] Module.End ℝ V
  | 0 => b₀
  | 1 => b₁
  | 2 => b₂
  | _ => b₃

structure Follows (j : ℕ) (x : ℕ → V) (u : V) : Prop where
  low : ∀ n, Low j (x n)
  leading : Strong (fun n => scale n j • x n) u

theorem Follows.sub (h : Follows j x u) (e : Follows j y v) :
    Follows j (fun n => x n-y n) (u-v) :=
  ⟨fun n => (h.low n).sub (e.low n),by simpa only [smul_sub] using h.leading.sub e.leading⟩

theorem Follows.action (h : Follows j x u) (X : Drift) :
    Follows j (fun n => D X (x n)) (D X u) :=
  ⟨fun n => (h.low n).action X,by simpa only [map_smul] using h.leading.apply (D X)⟩

theorem Follows.next (h : Follows j x u) (hj : j < 4) (f : R) :
    Follows (j+1) (fun n => H n f (x n)) (rise j f u) := by
  refine ⟨fun n => (h.low n).rise _ _,?_⟩
  interval_cases j
  · have he (n : ℕ) : N n^6 * δ n^6 = 1 := by
      rw [← mul_pow,δ,mul_inv_cancel₀ (N_pos n).ne',one_pow]
    have e (n : ℕ) : scale n 1 • H n f (x n) = b₀ f (scale n 0 • x n) := by
      rw [H_apply,(h.low n).stop₁ (by decide),(h.low n).stop₂ (by decide),
        (h.low n).stop₃ (by decide),smul_zero,smul_zero,smul_zero,add_zero,add_zero,add_zero,
        scale,show scale n 0 = 1 from rfl,smul_smul,he,one_smul,one_smul]
    simp_rw [e]
    exact h.leading.apply (b₀ f)
  · have e (n : ℕ) : scale n 2 • H n f (x n) =
        δ n^7 • b₀ f (scale n 1 • x n) + b₁ f (scale n 1 • x n) := by
      rw [H_apply,(h.low n).stop₂ (by decide),(h.low n).stop₃ (by decide),
        smul_zero,smul_zero,add_zero,add_zero,scale,scale,smul_add,smul_smul,smul_smul,
        map_smul,map_smul,smul_smul,← pow_succ]
      congr 2
      have hn := N_pos n
      unfold δ
      field_simp
    simp_rw [e]
    simpa only [zero_add] using
      ((h.leading.apply (b₀ f)).tiny (m:=7) (by decide)).add (h.leading.apply (b₁ f))
  · have e (n : ℕ) : scale n 3 • H n f (x n) =
        δ n^8 • b₀ f (scale n 2 • x n) + δ n^1 • b₁ f (scale n 2 • x n) +
        b₂ f (scale n 2 • x n) := by
      rw [H_apply,(h.low n).stop₃ (by decide),smul_zero,add_zero,scale,scale]
      simp only [smul_add,smul_smul,map_smul]
      have hn := N_pos n
      unfold δ
      rw [show (N n) ^ 3 * (N n)⁻¹ ^ 6 = (N n)⁻¹ ^ 8 * N n ^ 5 by field_simp,
        show N n ^ 3 * N n = (N n)⁻¹ ^ 1 * N n ^ 5 by field_simp,
        show N n ^ 3 * N n ^ 2 = N n ^ 5 by ring]
    simp_rw [e]
    simpa only [zero_add] using
      (((h.leading.apply (b₀ f)).tiny (m:=8) (by decide)).add
        ((h.leading.apply (b₁ f)).tiny (m:=1) (by decide))).add (h.leading.apply (b₂ f))
  · have e (n : ℕ) : scale n 4 • H n f (x n) =
        δ n^9 • b₀ f (scale n 3 • x n) + δ n^2 • b₁ f (scale n 3 • x n) +
        δ n^1 • b₂ f (scale n 3 • x n) + b₃ f (scale n 3 • x n) := by
      rw [H_apply,show scale n 4 = 1 from rfl,scale,one_smul]
      simp only [map_smul,smul_smul]
      have hn := N_pos n
      unfold δ
      congr 4 <;> field_simp
    simp_rw [e]
    simpa only [zero_add] using
      ((((h.leading.apply (b₀ f)).tiny (m:=9) (by decide)).add
        ((h.leading.apply (b₁ f)).tiny (m:=2) (by decide))).add
          ((h.leading.apply (b₂ f)).tiny (m:=1) (by decide))).add (h.leading.apply (b₃ f))

theorem Follows.short (h : Follows j x u) (hj : 0 < j) (hk : j < 4) :
    Strong x 0 := by
  have aux {m : ℕ} (hm : m ≠ 0) (he : ∀ n, scale n j = N n ^ m) : Strong x 0 := by
    have e (n : ℕ) : δ n^m • scale n j • x n = x n := by
      rw [he,smul_smul,← mul_pow,δ,inv_mul_cancel₀ (N_pos n).ne',one_pow,one_smul]
    simpa only [e] using h.leading.tiny hm
  interval_cases j
  · exact aux (m:=6) (by decide) (fun _ => rfl)
  · exact aux (m:=5) (by decide) (fun _ => rfl)
  · exact aux (m:=3) (by decide) (fun _ => rfl)

theorem Follows.full (h : Follows 4 x u) : Strong x u := by
  simpa only [show ∀ n, scale n 4 = 1 from fun _ => rfl,one_smul] using h.leading

#print axioms Follows.next
#print axioms Follows.short
end ADM.Quantum.ScalarWard.Four
