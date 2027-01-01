# The scalar spacetime metric realizes the tilt equations

Import `SliceDual` and open `ADM.Slice.Dual`. For any frame $f$ and complex normed fiber $E$, `normal f E S A x i` is the real normal component times the identity on $E$ when the surface is good at the finite set $S$. The total function returns zero otherwise. `metric f E` gives the marked spacetime matrix of $g$ times the identity. `inverse f E` uses only the event and returns zero at events lying outside every admissible jet.

For each covered event $p$, pairing against the unit normal and three spatial tangents separates spacetime vectors. Finite dimensionality gives a bijection $g_p:V\to V^*$. In marked coordinates `row u` is the covector with entries $u$, and
\[
 G_p(u,v)= (\mathrm{row}\ v)(g_p^{-1}(\mathrm{row}\ u))\,1_E.
\]
`inverse_symm` holds everywhere. `block_inverse` proves both matrix inverse laws at every covered event and `localInverse E ht` supplies `Pair.LocalInverse` from horizontal jet membership at time $t$.

For any admissible immersion differential $L$ at $p$, `raiseAt_eq` proves
\[
 g_p^{-1}\ell=-\ell(n)n+L\big(\mathrm{up}_{p,L}(\ell\circ L)\big).
\]
Thus all choices of $L$ give the same event inverse. Holding $L$ fixed locally also proves smoothness of $g$ and $g^{-1}$ from the frame axioms alone. See `ambient_smooth`, `raising_smooth`, `metric_entry_smooth` and `inverse_entry_smooth`.

The graph conormal $\ell=(1,-dF)$ annihilates $L$, hence $G_p(\ell,\ell)=-\ell(n)^2 1_E$. The theorem `tilt_unit E hg hx` proves exactly `TiltUnit` for a good graph at any marked point. `unitAt E r hg hz hn` transfers it to the center of a supplied `Pair.Tests` representation, and `good_on` derives the needed germ condition on an admissible graph.

The common scalar background is a commuting example. The construction does not produce a noncommuting metric, choose a quantum state or independently establish the section constraint algebra. The five Lean modules passed serial `-j2 --trust=0 -DwarningAsError=true` checks, with only `propext`, `Classical.choice` and `Quot.sound` in the reported axioms.
