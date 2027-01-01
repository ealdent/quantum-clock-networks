import JetWardLimitRaw

/-! # Swapping slots in a word, with the scalar covariance derived from weak HD -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Ordered
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 265000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable (A : Scheme E) {k n : ℕ}

def exchange (o i : Fin k) : Net (Fin k) E := fun n =>
  plain A k n - (plain A k n).domDomCongr (Equiv.swap o i)

theorem exchange_apply (o i : Fin k) (n : ℕ) (f : Fin k → R) :
    exchange A o i n f = plain A k n f - plain A k n (f ∘ Equiv.swap o i) := rfl

theorem exchange_word (o i : Fin k) (n : ℕ) (f : Fin k → R) :
    exchange A o i n f = (A n).word (List.ofFn f) -
      (A n).word (List.ofFn (f ∘ Equiv.swap o i)) := by
  rw [exchange_apply,plain_word,plain_word]

theorem exchange_alt (o i : Fin k) : Alternating o i (exchange A o i) := by
  intro n f
  have he : (f ∘ Equiv.swap o i) ∘ Equiv.swap o i = f := by
    funext t
    simp only [Function.comp_apply,Equiv.swap_apply_self]
  rw [exchange_apply,exchange_apply,he,neg_sub]

theorem update_swap (o i j : Fin k) (f : Fin k → R) (u : R) :
    Function.update f j u ∘ Equiv.swap o i =
      Function.update (f ∘ Equiv.swap o i) (Equiv.swap o i j) u := by
  have h := Function.update_comp_eq_of_injective f (Equiv.swap o i).injective
    (Equiv.swap o i j) u
  rwa [Equiv.swap_apply_self] at h

theorem exchange_change (o i : Fin k) (u : R) (f : Fin k → R) (n : ℕ) :
    state A (changeOp A u f - changeOp A u (f ∘ Equiv.swap o i)) n =
      response (fun _ => 1/2) u (exchange A o i n) f := by
  simp only [changeOp,state,Pi.sub_apply,LinearMap.sub_apply,Finset.sum_apply,
    LinearMap.sum_apply,response,exchange_apply,Finset.sum_sub_distrib,plain_apply]
  congr 1
  symm
  apply Finset.sum_equiv (Equiv.swap o i) (by simp)
  intro l _
  rw [update_swap,Function.comp_apply,Equiv.swap_apply_self]
  rfl

variable {A}
theorem exchange_caps (hc : WordCap A k) (o i : Fin k) : Caps (exchange A o i) := by
  intro f
  simp_rw [exchange_word]
  exact (hc _ List.length_ofFn).sub (hc _ List.length_ofFn)

theorem exchange_regular (hr : Smeared A) (o i : Fin k) : Regular (exchange A o i) := by
  intro n f j v
  change Small (fun g => ⟪v,exchange A o i n (Function.update f j g)⟫_ℝ)
  simp only [exchange_apply,update_swap,plain_apply,state,inner_sub_right]
  exact (product_row hr f j v (A n).seed).sub
    (product_row hr (f ∘ Equiv.swap o i) (Equiv.swap o i j) v (A n).seed)

theorem exchange_full (hw : WeakHD A k) (o i : Fin k) :
    FullSpatial (exchange A o i) := by
  intro u f g
  obtain ⟨D,hd⟩ := hw u
  have hr (v : Fin k → R) :=
    (product_response hd (by omega) v).sub (product_response hd (by omega) (v ∘ Equiv.swap o i))
  simpa only [exchange_change] using (hr f).test (hr g) hd

theorem local_exchange {o i : Fin k} (he : o ≠ i)
    (hd : Contact o i (exchange A o i))
    (hr : Smeared A) (hc : Caps (exchange A o i)) (hw : WeakHD A k)
    (f : Fin k → R) :
    Fades (fun n => (A n).word (List.ofFn f) - (A n).word (List.ofFn (f ∘ Equiv.swap o i))) := by
  simpa only [exchange_word] using vanish he hd hc (exchange_regular hr o i).lower
    (exchange_full hw o i) (exchange_alt A o i) f

#print axioms exchange_regular
#print axioms exchange_full
#print axioms local_exchange
end ADM.Quantum.JetWard.Regulated.Ordered
