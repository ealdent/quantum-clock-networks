import YamabeTrace

/-! Pairings against arbitrary positive spatial metrics separate
symmetric tensors. These probes need no solution of a normal equation. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


theorem metric_separates (B : Tensor R) (h : Sym B)
    (he : ∀ w : Q, pair B (g w).q = 0) : B = 0 := by
  have hd : pair B delta = 0 := he (flat 0)
  have a : ∀ᶠ t : ℝ in 𝓝 0, Admissible (delta + t • B) :=
    admissible_line (admissible (flat 0)) h
  have k : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ Admissible (delta + t • B) :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (a.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,hq⟩ := k.exists
  have e : pair B (delta + t • B) = 0 := he (config _ 0 hq)
  have et : t • B = algebraMap ℝ R t • B := by
    funext i j
    exact Algebra.smul_def t (B i j)
  rw [pair_add,hd,zero_add,et,pair_mul] at e
  funext i j
  apply eval_ext
  intro x
  have hx : atPoint B x = 0 := by
    by_contra hn
    have hp := Chern.metric_norm_pos (flat 0) B x hn
    rw [flat_q,delta_both] at hp
    have he' := congrArg (eval x) e
    rw [map_mul,map_zero] at he'
    exact (mul_pos ht hp).ne he'.symm
  rw [Pi.zero_apply,Pi.zero_apply,map_zero]
  exact congrArg (fun A => A i j) hx

theorem related_of_comparison {y z : Q}
    (he : ∀ w : Q, comparison y z * comparison z w = 3 * comparison y w) :
    Related y z := by
  let f : R := (1/3:ℝ) • comparison y z
  have hb : f • (g z).b - (g y).b = 0 := by
    apply metric_separates
    · intro i j
      change f * (g z).b i j - (g y).b i j = f * (g z).b j i - (g y).b j i
      rw [(g z).sb i j,(g y).sb i j]
    intro w
    rw [sub_pair,scale_pair]
    change f * comparison z w - comparison y w = 0
    unfold f
    rw [smul_mul_assoc,he]
    apply eval_ext
    intro x
    rw [map_sub,map_smul,map_mul,map_ofNat,map_zero,smul_eq_mul]
    ring
  have hq : (g z).q = f • (g y).q := by
    have a := congrArg (fun B => act (act (g z).q B) (g y).q) (sub_eq_zero.mp hb)
    dsimp only at a
    rw [act_scale,(g z).reverse,scale_act,delta_act,act_assoc,(g y).inverse,act_delta] at a
    exact a.symm
  refine related_scale ?_ hq
  intro x
  have p : 0 < eval x ((g z).q 0 0) := (admissible z).2.1 x
  rw [hq,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,map_mul] at p
  exact pos_of_mul_pos_left p ((admissible y).2.1 x).le

#print axioms metric_separates
#print axioms related_of_comparison
end ADM.Quantum.Yamabe
