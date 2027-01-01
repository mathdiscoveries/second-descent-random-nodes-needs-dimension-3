# Proof obligations

All eight compared theorems have Lean proofs. No external theorem is a hypothesis, and no open
problem is registered.

## What was hard

* **Limits in probability without means.** In dimensions one and two the mean of `V` is infinite
  for `2 ≤ n ≤ p`, so the first and higher moments of `V` cannot be used. In dimension one this
  is due to Xu and Shen (`arXiv:2609.29286`, Theorem 6), and for square matrices of order at
  least two to Tucci and Whiting (`arXiv:1202.3184`, Theorem 3). The Lean proof is independent of theirs and also covers
  dimension two. The proofs of the limits bound the probability that one node lies
  very close to the span of the others and truncate there.
* **Some cubes are badly conditioned.** One such cube can keep the patching bound from applying to
  all nodes at once. A cube is dead when every trigonometric polynomial of norm at most one that
  vanishes at the nodes is extremely small on all of it. In dimension two and above a dead cube
  forces many nodes into small cells that are overcrowded or badly conditioned, and an exponential
  moment shows that this is very rare. Outside the event that some cube is dead, revealing a chain
  of nodes one after another bounds the probability that one node stays extremely close to the
  span of the others after every allowed small deletion.
* **The exponent in dimension one** is governed by a window of nodes whose length is of order
  `log n`. The upper and the lower bound for it come from different arguments, which meet at the
  root of the same integral equation.

## What the theorems do not say

* No rate of convergence is given.
* The constants for dimension two and above are expectations over a Poisson process, not closed
  formulas.
* In dimension one only the power of `n` is determined, not factors smaller than every power.
