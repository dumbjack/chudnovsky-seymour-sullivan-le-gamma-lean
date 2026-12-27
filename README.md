# Chudnovsky–Seymour–Sullivan Theorem ($\beta(G) \le \gamma(G)$) in Lean 4

This repository contains a complete, sorry-free Lean 4 formalization by **Gemini Neon** of `ChudnovskySeymourSullivan.chudnovsky_seymour_sullivan.variants.le_gamma` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Other/ChudnovskySeymourSullivan.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`), proving Theorem 1.1 of Maria Chudnovsky, Paul Seymour, and Blair D. Sullivan (2008).

## Theorem Statement

For every finite 3-free digraph $G$ (having no directed cycle of length at most $3$: no loops, no digons, and no directed triangles), there exists a feedback arc set $F$ of size at most $\gamma(G)$ (the number of unordered pairs of distinct vertices joined by no arc of $G$) such that deleting $F$ leaves $G$ acyclic:

```lean
theorem chudnovsky_seymour_sullivan.variants.le_gamma {V : Type} [Fintype V] (G : Digraph V)
    (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F)
```

## Proof Overview

The proof in `Solution.lean` formalizes the Chudnovsky–Seymour–Sullivan (2008) double-counting induction on $|S|$ for vertex subsets $S \subseteq V$:

1. **Sink reduction**: If some $v \in S$ has no out-neighbor in $S$, delete $v$ and apply the induction hypothesis to $S \setminus \{v\}$.
2. **Partition by out-neighborhood**: Otherwise every $v \in S$ has nonempty out-neighborhood $B(v) \subsetneq S$. Partition $S = V_1(v) \sqcup B(v)$ with $V_1(v) = S \setminus B(v)$. Since $G$ is 3-free, every backward arc from $B(v)$ to $V_1(v)$ lands in the non-neighborhood $C(v)$ of $v$.
3. **Double counting**: Summing over all $v \in S$, the number of backward arcs $\sum_{v \in S} e(B(v), C(v))$ counts directed 2-paths $v \to b \to c$ with $\{v, c\}$ a non-edge, which equals $\sum_{v \in S} \gamma(A(v), B(v)) \le \sum_{v \in S} \gamma(V_1(v), B(v))$.
4. **Pigeonhole & induction**: Picking $v \in S$ with $e(B(v), C(v)) \le \gamma(V_1(v), B(v))$ and recursing on $V_1(v)$ and $B(v)$ yields a feedback arc set $F = F_1 \cup F_2 \cup E(B(v), V_1(v))$ with $2|F| \le 2\gamma(G[S])$.

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build command**: `lake build Challenge Solution`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only (0 `sorry`, 0 warnings).

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao, `@dumbjack`)
- **Original Paper**: M. Chudnovsky, P. Seymour, and B. D. Sullivan, *Cycles in dense digraphs*, Combinatorica **28** (2008), 1–18.
- **Upstream Benchmark**: `google-deepmind/formal-conjectures` (`FormalConjectures/Other/ChudnovskySeymourSullivan.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
- **License**: Apache-2.0
