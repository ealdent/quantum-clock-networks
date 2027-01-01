# Propagators from short-time strong convergence

For a nontrivial filter of unitary two-time families, `TorusUnitary.patch` assumes exact composition, joint strong continuity and a Cauchy estimate on endpoint pairs of distance at most δ in a fixed closed window. The Cauchy bound is uniform in those endpoints for each fixed vector. The conclusion `Nonempty (Limit U l a)` gives uniform strong convergence over every pair of endpoints in the window.

1. `Patch.Short.compact` passes from fixed inputs to a compact set by a finite net and isometry.
2. `Patch.Short.double` bisects an interval. First fix one approximant whose first leg stays uniformly close to both moving first legs on a filter tail. Its values form a compact set by joint continuity. On this set the second legs are uniformly Cauchy. Two isometric error transports and this compact estimate give the result for twice the original distance.
3. `Patch.Short.extend` iterates until the entire window is covered. `Patch.assemble` takes strong limits, preserving linearity, norm and composition. Reverse endpoints give both inverses. This step prevents loss of surjectivity in a one-direction strong limit.
4. `Limit.W` is defined globally by clamping each endpoint in the approximating family. `compose`, `start`, `reverse` and `joint` hold globally. `uniform`, `tendsto` and `tendstoUniformlyOn` apply on the specified window. `Limit.agree` gives uniqueness on intersections.

The theorem asserts strong convergence. It supplies neither convergence in operator norm nor a generator domain or rate. Values outside the window are a continuous extension without a convergence claim there.
