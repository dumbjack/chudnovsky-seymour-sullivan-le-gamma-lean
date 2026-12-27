/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

namespace ChudnovskySeymourSullivan

variable {V : Type*}

/-- `G` is $3$-free: it has no directed cycle of length at most $3$, that is, no loop, no digon
and no directed triangle. -/
def IsThreeFree (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, G.Adj u v → ¬ G.Adj v u) ∧
    ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj w u

/-- `G` has no directed cycle. -/
def IsAcyclic (G : Digraph V) : Prop := ∀ v, ¬ Relation.TransGen G.Adj v v

/-- $\gamma(G)$: the number of unordered pairs of distinct vertices joined by no arc of `G`. -/
noncomputable def nonEdgeCount (G : Digraph V) : ℕ :=
  (G.toSimpleGraphInclusiveᶜ).edgeSet.ncard

/-- `G` with the arcs in `F` deleted. -/
def deleteArcs (G : Digraph V) (F : Finset (V × V)) : Digraph V where
  Adj u v := G.Adj u v ∧ (u, v) ∉ F

/-- If $G$ is $3$-free, then $\beta(G) \le \gamma(G)$ [CSS08, 1.1]. -/
theorem chudnovsky_seymour_sullivan.variants.le_gamma {V : Type} [Fintype V] (G : Digraph V)
    (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  sorry

end ChudnovskySeymourSullivan
