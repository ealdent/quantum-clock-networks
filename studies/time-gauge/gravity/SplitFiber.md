# Unitary multiplication on sections of the GNS space

Import `SplitFiber` and use `ADM.Split.Finite.GNS.Fiber`.
`H` is L²(ℝ, dt, K), where K is the completed GNS space from `SplitGNS`.
`Family` is the type of real-indexed unitary operators on K.
`Strong U` means that t ↦ U(t)x is continuous for every fixed x.

`act U hU` is a unitary on H. Its representatives satisfy
(act(U)z)(t) = U(t)z(t) almost everywhere by `act_ae`.
The common Lipschitz constant one gives joint continuity of (t,x) ↦ U(t)x.
Composing with t ↦ (t,z(t)) gives strong measurability of the result.
The proof requires no separability assumption on K.

`act_comp`, `act_trans`, `act_symm`, and `act_id` transport the pointwise
laws to operators. `act_eq_iff` proves that two such actions agree on H
exactly when their fibre operators agree at every point. For each t and x,
use the section equal to x on (t−1,t+1) and zero elsewhere. Continuity
extends the resulting almost-everywhere equality across the open interval.
`act_eq_id_iff` and `act_injective` give the identity test and injectivity.

`act_tendsto_of_ae` handles almost-everywhere strong convergence along
countably generated filters. It applies dominated convergence to the squared
norm of the pointwise difference, bounded by 4‖z(t)‖². The integral
identity `act_norm_sub_sq` avoids any common choice of representatives
for uncountably many parameter values. `act_continuous` and `act_joint`
give continuity in a real external parameter and jointly with the section.
The fibre coordinate itself is unchanged by these operators.
