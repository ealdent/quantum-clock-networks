# Does the JT theory supply a division its frames break?

24 December 2026 · Research notes · Unreviewed, with Lean checks

**It supplies one, and it supplies its opposite.** The source construction labels the cuts of each light ray by their share of proper distance. The clock proposal holds matter at a fixed share of affine length. The two labels differ by a known function of the reading whenever the diamond is not small against the curvature radius. So on the solutions with a sharp dilaton gain, a cut kept at one of the paper's labels moves through matter that stays still, and the entanglement across it is a history that no change of description removes. The fields on the ray point the other way: in the same solutions every cut that the dilaton or the matter can mark stays at one affine fraction at every reading. Nothing in the minimal theory says which kind of cut bounds an observer's parts.

Part of [Which part of a quantum clock fixes the history?](../README.md) It continues the notes on [parts](../parts/README.md) and on the [JT clock](../jt/README.md). No priority is claimed.

**Sources.** The geometry is section 2 of Chandrasekaran, "An algebraic quantization of gravity from the null cone", [arXiv:2611.34924](https://arxiv.org/abs/2611.34924). I read sections 2.1 and 2.2 of version 1, dated 25 November 2026, through an automated page reader. Versions 2 to 5 were not compared. The clock proposal is the separate note examined in the [review](../../../processed/jt-clock-review/README.md), which makes the dilaton gain the clock's energy. Everything else is taken from the notes in this folder's siblings.

## What the question asks

The [parts](../parts/README.md) note showed that a division of the rest of the universe into parts gives quantities that are the same in every description respecting it. For the JT clock it found that matter is still at fixed affine fractions, so a division can show change only if the frames between the rules do not respect it.

A division here is a cut of a light ray: the matter on the tip side and the matter on the corner side. A description keeps the parts fixed when the cut keeps its label from one reading to the next. Three statements hold for any group of frames acting on states and on divisions, and any quantity $I$ of the two together that is unchanged when both are transformed ([Cut](Cut.lean)).

| Statement | Lean |
|---|---|
| If the state and the division are carried by the same frames, $I$ is the same at every reading. | `same_rule` |
| If the state is still under one rule and the division is fixed under another, $I$ at a reading is that of the still state seen through the frame between the two rules. | `through_frame` |
| If $I$ differs at two readings, no frames at all make both the state and the division the same at those readings. | `moving_parts` |

So the question is whether the theory marks a cut whose affine fraction depends on the reading.

## What the theory supplies

| Structure | Where it comes from | Affine fraction at reading $s$ | Moves? |
|---|---|---|---|
| The two rays | Separate matter profiles on the left and right rays | not a cut of a ray | No. Every frame acts along each ray. |
| The tip and the corner | The ends of the ray | $0$ and $1$ | No |
| **A cut at the paper's label $v$** | The paper labels cuts on each ray by $v=2\lambda/w$, with $\lambda$ the proper distance from the centre on a slice of constant $\tau$ and $w$ the proper width | $\sinh(va)/\sinh a$ with $a=w/2L$ and $\sinh a=e^{s}$ | **Yes, for every $0<v<1$** |
| A cut at fixed proper distance $\lambda$ from the line through the two tips | The metric and the curvature radius $L$ | $\sinh(\lambda/L)\,e^{-s}$ | Yes |
| A cut at fixed distance $d$ from the far corner | The same | $\sinh^2(d/2L)\,e^{-2s}$ | Yes |
| A cut at fixed proper time $T$ before the future tip | The same | $\cos^2(T/2L)-\sin^2(T/2L)\,e^{-2s}$ | Yes |
| A cut at a fixed share of the paired side, from the opposite tip | Free transport across the diamond ([JT clock](../jt/README.md), third rule) | the point whose odds $q/(1-q)$ are a constant divided by $1+e^{2s}$ | Yes |
| **A level or an extremum of the dilaton, or any point marked by the matter** | The fields on the ray | a fixed number in a sharp gain sector | **No** |
| The largest allowed diamond | A bound on the reading | not a point of the ray | |
| The timelike boundaries | $\sigma=\pm\pi/2$ | at infinite affine distance | |

The paper's section 2 names no horizon, no observer and no worldline. Its matter is one massless scalar with profiles on the two rays. The profiles commute apart from one constant mode shared by both rays, so even the division into rays is not an exact product. The paper gives the algebra of the whole diamond and no division of it.

## Where each cut sits

Use the strip coordinates of the paper, $ds^2=L^2\sec^2\sigma\,(-d\tau^2+d\sigma^2)$, with the tip at $\tau=-\sigma_S$, $\sigma=0$ and the corners at $\tau=0$, $\sigma=\pm\sigma_S$. For two points write $\xi$ for minus their inner product in the embedding, in units of $L^2$. It is $1$ on a light ray, and $\cosh(d/L)$ at spacelike distance $d$. The second fact is standard and is not formalized.

| Statement | Lean |
|---|---|
| A point of the right ray has $\xi=1$ with the tip and with its own corner. | `from_tip`, `from_near_corner` |
| Its distance $\lambda$ from the line through the tips has $\cosh(\lambda/L)=1/\cos\sigma$, so $\sinh(\lambda/L)=\tan\sigma=u/L$. This is the paper's relation between $\lambda$ and the affine distance $u$. | `to_axis`, `axis_sinh` |
| Its distance $d$ from the far corner has $\cosh(d/L)=1+2\,(u/L)(u_*/L)$, so $\sinh^2(d/2L)=(u/L)(u_*/L)$. | `to_far_corner`, `half` |
| The width has $\cosh(w/L)=1+2\,(u_*/L)^2$, so $\sinh(w/2L)=u_*/L=e^{s}$. The reading is the logarithm of the hyperbolic sine of half the width. | `width`, `half` |
| The paper's label $v$ sits at affine fraction $q=\sinh(va)/\sinh a$. It is $0$ and $1$ at the ends. For $0<v<1$ and positive width it is strictly less than $v$. | `fraction_ends`, `below`, `fraction_below` |
| The paper's midpoint sits at $q=1/\bigl(2\cosh(w/4L)\bigr)$, which falls strictly as the diamond widens. | `midpoint`, `midpoint_moves` |
| A cut at affine fraction $c\,e^{-ns}$ with $c,n>0$ falls strictly as the reading grows. | `rigid_moves` |

For the paper's midpoint the affine fraction is $0.485$ at $w=L$, $0.324$ at $w=4L$ and $0.133$ at $w=8L$. For a small diamond $q\approx v\,[1-(1-v^2)\,w^2/24L^2]$, so the two labels agree to second order in $w/L$.

That every label $0<v<1$ falls strictly, and not only the midpoint, is checked by the [script](check.py) for eleven labels at seven widths in exact arithmetic. A proof needs $x\coth x$ to be increasing and is not formalized.

**The frame.** The change from the paper's labels to affine fractions relabels the ray by $q=\sinh(va)/\sinh a$ at each reading. It fixes both ends. It carries the part of the ray below label $v_0$ to the part below a fraction that depends on the reading. So it respects no cut strictly between the ends. This is a frame of the kind studied in the JT note, and the [review](../../../processed/jt-clock-review/README.md) gives its matter term, $\int h\,T$ with $h$ the difference of the two label velocities.

## The dilaton stays with the affine fraction

Along a ray the dilaton obeys $\Phi''=-T$ in any affine label, with $T$ the matter stress in that label. With the tip value $\Phi_0$ and the corner value $C$,

$$\Phi(q)=(1-q)\,\Phi_0+q\,C+\int_0^1[\min(q,x)-qx]\,T(x)\,dx ,$$

as in the [geometry note](../../../processed/jt-observer/geometry/README.md). The profile is fixed by the two end values and the stress at each affine fraction, and by nothing else ([Cut](Cut.lean) `profile_unique`). The script confirms the formula on polynomial profiles.

In a sharp gain sector none of those inputs depends on the reading. The corner values are fixed charges. The gain $G=C_R+C_L-2\Phi_0$ is sharp, so the tip value is fixed. Matter is still at fixed affine fraction, so $T(q)$ is the same at every reading. Therefore the whole profile $\Phi(q)$ is the same function of the affine fraction at every reading, and so is every point it can mark: a level, an extremum, or any point defined from the dilaton and the matter together. Without matter the statement is elementary (`level`).

For contrast, keep one spacetime and lengthen the ray. The dilaton and the matter then stay at fixed affine distance, the gain changes with the length, and an extremum of the dilaton moves in affine fraction. The script works one polynomial case. That family is not a sharp gain sector.

This agrees with two remarks in the sibling notes. The [autonomy study](../../../processed/jt-autonomy/README.md) says that coordinates anchored by the metric and observables anchored by the dilaton must be distinguished. The [relational note](../../../processed/jt-memory/relational/README.md) shows that a point chosen by a dilaton value depends on the matter. Here it depends on the matter and not on the reading.

## The answer as a table

A clock energy made sharp decides the rule under which the state is still. A way of marking cuts decides the rule under which the parts are fixed. Change that no description removes appears exactly when the two rules differ.

| State still at | Parts cut at an affine fraction, or by the dilaton | Parts cut at the paper's label | Parts cut at a fixed proper distance |
|---|---|---|---|
| Affine fraction (gain sharp) | No change | **Change** | Change |
| The paper's label (its own momentum sharp) | Change | No change | Change |
| Affine distance (corner slope sharp) | Change | Change | No change |

The diagonal is silent by `same_rule`. Each entry off it is the still state seen through the frame between two rules (`through_frame`), and that frame moves every interior cut. "Change" means the cut moves through the still state. The entanglement across it then changes unless the state has the same entanglement across every cut in the range swept. The clock proposal built on the paper's construction is the first row, and the paper's own labelling is the second column.

In the first column the dilaton entry holds for the first row only. In the other two rows the stress at fixed affine fraction changes with the reading, so the dilaton profile does too. Those two entries are written arguments.

## A state that is still and a cut that moves

Three two-level sites carry $|0\rangle$ on the first and $\tfrac35|00\rangle+\tfrac45|11\rangle$ on the other two. The first site alone is pure. The first two together have purity $337/625$ ([Cut](Cut.lean) `second_hand`). The state did not change. The cut did.

The [script](check.py) runs six sites along a ray with a fixed state of three entangled pairs, at seven widths from about a quarter of the curvature radius to twenty-six times it.

| Cut kept at | Purity across the cut, reading by reading |
|---|---|
| Affine fraction $1/2$ | 0.264 at every reading |
| The paper's label $1/2$ | 0.264, 0.264, 0.264, 0.403, 0.539, 1, 1 |
| Fixed distance from the line through the tips | outside, 0.403, 0.403, 0.539, 1, 1, 1 |
| Fixed distance from the far corner | outside, 0.264, 0.539, 1, 1, 1, 1 |

Frames on single sites, different at every reading, leave every row as it is. A relabelling that carries one site across the cut changes the value. "Outside" means the cut lies beyond the corner at that reading.

The history in each moving row is one fixed function, the entanglement of the still state across a cut at fraction $q$, read at $q=q_c(s)$. The geometry sets $q_c(s)$ and it is the same for every state. So this change carries no law of motion for the matter. It is a second hand geared to the dial.

## What this does and does not show

- **The first row is the proposal.** That a sharp gain holds matter still at fixed affine fraction is the review's identity for the gain as the momentum of the reading, under the assumptions stated there. It was not rederived here.
- **Supplied is not selected.** The theory marks cuts that move and cuts that do not. The paper labels cuts by proper distance. The dilaton, which is the theory's own dynamical field, marks cuts by affine fraction. Which one bounds what an observer can reach is the access question that the [review](../../../processed/jt-clock-review/README.md) left open.
- **The curvature radius does the work.** In flat space a diamond has no size except in borrowed units, and a point of the ray has one label, its fraction. The paper's label then equals the affine fraction, and a fixed proper distance has no meaning inside the theory. Every moving cut in the table uses $L$.
- **Small diamonds show almost nothing.** The paper's cut moves by a fraction of order $(w/L)^2$.
- **Field matter.** For a field the entanglement across a cut needs a cutoff, and the cutoff needs its own rule for how it scales with the reading. Different rules give different answers. The six-site model stands in for it here. The [field](../field/README.md) note does the calculation for the vacuum of the strip. There a single cut has no invariant at all, the answer is the width of the cutoff in the parameter of the vacuum's flow, and the two rays give a finite number that grows with the reading.
- **Is the frame a unitary?** The relabelling is a map of the ray. Whether it acts as a unitary on the field's Hilbert space is not shown. The [continuum note](../../../processed/jt-autonomy/continuum/README.md) found an obstruction to a related one-sided dilation in the ordinary vacuum and a construction in a different representation. If there is no unitary, the two rules are different theories and not two descriptions of one.
- **The regulator.** The paper stops each ray at a cap with label $\varepsilon$. It is set to zero here, as in the sibling notes.
- **Extensions.** The ring and the dynamical boundary of the [memory study](../../../processed/jt-memory/README.md) add matter that sits at a dilaton value and moves by its own equations. Those marked points are not analysed here.
- **Written only.** The link between $\xi$ and distance, the strict fall of every label, the content of the three-by-three table beyond its first row and second column, and all statements about what is physical.

## Files

| File | Contents |
|---|---|
| [Cut.lean](Cut.lean) | The strip distances, the affine fraction of the paper's label, uniqueness of the dilaton profile, the three general statements, and the three-site example. Twenty-one audited declarations. |
| [check.py](check.py) | Exact arithmetic: 28 pairs of points of the strip, 77 affine fractions of the paper's labels, the other moving cuts, the six-site model with its frames, and the dilaton formula on polynomial profiles. |
