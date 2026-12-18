# The Frattini quotient of a witness

Suppose $G$ is infinite and finitely generated and every proper subgroup is locally finite. Its Frattini subgroup $\Phi(G)$, the intersection of its maximal proper subgroups, contains every proper normal subgroup. Moreover, $G/\Phi(G)$ is infinite and simple.

Let $N$ be proper and normal, and let $M$ be a maximal proper subgroup. If $M$ fails to contain $N$, maximality gives $MN=G$. Then the locally finite group $M$ surjects onto the finitely generated group $G/N$. Lift finitely many generators to $M$. They generate a finite subgroup of $M$, so its image is all of $G/N$ and the quotient is finite. A finite quotient has trivial image here because an infinite finitely generated group with locally finite proper subgroups admits no proper subgroup of finite index. This contradicts the choice of $N$.

Finite generation ensures that a chain of proper subgroups has proper union, so maximal proper subgroups exist. Thus $\Phi(G)$ is proper. It is characteristic and contains every proper normal subgroup, so it is the greatest proper normal subgroup. The correspondence between normal subgroups upstairs and downstairs then makes $G/\Phi(G)$ simple. The same finite-image argument makes it infinite.

The existing quotient argument shows that the bounded exponent and locally finite proper subgroup conditions also pass to the quotient. Thus this gives a canonical simple quotient for any witness to Kourovka 15.68. The existence of a witness remains open. [Prior simple-quotient reduction](https://github.com/lean4human/L4H-20261217-131621-56B1-LocallyFiniteProperSubgroups/issues/2) · [Frozen target](https://github.com/lean4human/L4H-20261217-131621-56B1-LocallyFiniteProperSubgroups/blob/6b28f5530bcd3edbb5b923ec5bde750dd732ccee/lean/targets/proposition/Target.lean)

Compile the frozen `lean/targets/proposition/Target.lean` as `Target.olean` on the Lean search path. Lean 4.35.0 checked `FrattiniReduction.lean` at trust level zero with warnings treated as errors using Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Developed in Codex with GPT-6 and shared under CC BY 4.0.
