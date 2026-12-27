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

section Proof

open Classical

private def isNonEdge {V : Type*} (G : Digraph V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u

private lemma isNonEdge_symm {V : Type*} {G : Digraph V} {u v : V}
    (h : isNonEdge G u v) : isNonEdge G v u :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private def restrictDigraph {V : Type*} (G : Digraph V) (S : Finset V) : Digraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v

private noncomputable def ordNonEdges {V : Type*} (G : Digraph V) (S : Finset V) :
    Finset (V × V) :=
  (S ×ˢ S).filter (fun p => isNonEdge G p.1 p.2)

private noncomputable def crossNonEdges {V : Type*} (G : Digraph V) (S₁ S₂ : Finset V) :
    Finset (V × V) :=
  (S₁ ×ˢ S₂).filter (fun p => isNonEdge G p.1 p.2)

private lemma ordNonEdges_mono {V : Type*} (G : Digraph V) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    ordNonEdges G S₁ ⊆ ordNonEdges G S₂ := by
  intro p hp
  simp only [ordNonEdges, Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨h hp.1.1, h hp.1.2⟩, hp.2⟩

private lemma card_crossNonEdges_comm {V : Type*} (G : Digraph V) (S₁ S₂ : Finset V) :
    (crossNonEdges G S₂ S₁).card = (crossNonEdges G S₁ S₂).card := by
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    simp only [crossNonEdges, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, isNonEdge_symm hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.swap_injective h
  · intro p hp
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    simp only [crossNonEdges, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, isNonEdge_symm hp.2⟩

private lemma card_ordNonEdges_union {V : Type*} (G : Digraph V) {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) :
    (ordNonEdges G (S₁ ∪ S₂)).card =
      (ordNonEdges G S₁).card + (ordNonEdges G S₂).card + 2 * (crossNonEdges G S₁ S₂).card := by
  have hunion :
      ordNonEdges G (S₁ ∪ S₂) =
        ((ordNonEdges G S₁ ∪ ordNonEdges G S₂) ∪ crossNonEdges G S₁ S₂) ∪
          crossNonEdges G S₂ S₁ := by
    ext ⟨u, v⟩
    simp only [ordNonEdges, crossNonEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product]
    tauto
  have h12 : Disjoint (ordNonEdges G S₁) (ordNonEdges G S₂) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [ordNonEdges, Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp hdisj hp1.1.1 hp2.1.1
  have h12_3 : Disjoint (ordNonEdges G S₁ ∪ ordNonEdges G S₂) (crossNonEdges G S₁ S₂) := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    simp only [ordNonEdges, crossNonEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product] at hp12 hp3
    rcases hp12 with hp1 | hp2
    · exact Finset.disjoint_left.mp hdisj hp1.1.2 hp3.1.2
    · exact Finset.disjoint_left.mp hdisj hp3.1.1 hp2.1.1
  have h123_4 :
      Disjoint ((ordNonEdges G S₁ ∪ ordNonEdges G S₂) ∪ crossNonEdges G S₁ S₂)
        (crossNonEdges G S₂ S₁) := by
    rw [Finset.disjoint_left]
    intro p hp123 hp4
    simp only [ordNonEdges, crossNonEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product] at hp123 hp4
    rcases hp123 with (hp1 | hp2) | hp3
    · exact Finset.disjoint_left.mp hdisj hp1.1.1 hp4.1.1
    · exact Finset.disjoint_left.mp hdisj hp4.1.2 hp2.1.2
    · exact Finset.disjoint_left.mp hdisj hp3.1.1 hp4.1.1
  rw [hunion, Finset.card_union_of_disjoint h123_4, Finset.card_union_of_disjoint h12_3,
    Finset.card_union_of_disjoint h12, card_crossNonEdges_comm]
  omega

private lemma transGen_stays_in_right {V : Type*} {G : Digraph V} {S₁ S₂ : Finset V}
    (hno : ∀ u ∈ S₂, ∀ v ∈ S₁, ¬ G.Adj u v)
    (hsub₂ : ∀ u v, G.Adj u v → v ∈ S₁ ∨ v ∈ S₂)
    {x y : V} (hx : x ∈ S₂) (hxy : Relation.TransGen G.Adj x y) :
    y ∈ S₂ := by
  induction hxy with
  | single h =>
    rcases hsub₂ _ _ h with hv | hv
    · exact (hno _ hx _ hv h).elim
    · exact hv
  | tail _ hlast ih =>
    rcases hsub₂ _ _ hlast with hv | hv
    · exact (hno _ ih _ hv hlast).elim
    · exact hv

private lemma isAcyclic_of_partition {V : Type*} (G : Digraph V) {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) {F₁ F₂ B : Finset (V × V)}
    (hB : ∀ u ∈ S₂, ∀ v ∈ S₁, G.Adj u v → (u, v) ∈ B)
    (h1 : IsAcyclic (deleteArcs (restrictDigraph G S₁) F₁))
    (h2 : IsAcyclic (deleteArcs (restrictDigraph G S₂) F₂)) :
    IsAcyclic (deleteArcs (restrictDigraph G (S₁ ∪ S₂)) (F₁ ∪ F₂ ∪ B)) := by
  set H := deleteArcs (restrictDigraph G (S₁ ∪ S₂)) (F₁ ∪ F₂ ∪ B)
  have hno : ∀ u ∈ S₂, ∀ v ∈ S₁, ¬ H.Adj u v := by
    intro u hu v hv hadj
    exact hadj.2 (Finset.mem_union_right _ (hB u hu v hv hadj.1.2.2))
  have hsub : ∀ u v, H.Adj u v → u ∈ S₁ ∨ u ∈ S₂ := by
    intro u v hadj
    exact Finset.mem_union.mp hadj.1.1
  have hsub₂ : ∀ u v, H.Adj u v → v ∈ S₁ ∨ v ∈ S₂ := by
    intro u v hadj
    exact Finset.mem_union.mp hadj.1.2.1
  intro x hx
  have hx_mem : x ∈ S₁ ∨ x ∈ S₂ := by
    obtain ⟨y, hy, -⟩ := Relation.TransGen.head'_iff.mp hx
    exact hsub x y hy
  rcases hx_mem with hx1 | hx2
  · apply h1 x
    have lift1 : ∀ {a b : V}, a ∈ S₁ → Relation.TransGen H.Adj a b →
        (Relation.TransGen H.Adj b x → False) ∨
        Relation.TransGen (deleteArcs (restrictDigraph G S₁) F₁).Adj a b := by
      intro a b ha hab
      induction hab with
      | single h =>
        rename_i b
        rcases hsub₂ a b h with hb1 | hb2
        · refine Or.inr (Relation.TransGen.single ⟨⟨ha, hb1, h.1.2.2⟩, ?_⟩)
          intro hf1
          exact h.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hf1))
        · refine Or.inl fun hbx => ?_
          have hx2' := transGen_stays_in_right hno hsub₂ hb2 hbx
          exact Finset.disjoint_left.mp hdisj hx1 hx2'
      | tail hab' hlast ih =>
        rename_i b c
        rcases hsub₂ b c hlast with hc1 | hc2
        · rcases hsub b c hlast with hb1 | hb2
          · rcases ih with hbad | hgood
            · exact Or.inl fun hcx => hbad (Relation.TransGen.head hlast hcx)
            · refine Or.inr (Relation.TransGen.tail hgood ⟨⟨hb1, hc1, hlast.1.2.2⟩, ?_⟩)
              intro hf1
              exact hlast.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hf1))
          · exact (hno b hb2 c hc1 hlast).elim
        · refine Or.inl fun hcx => ?_
          have hx2' := transGen_stays_in_right hno hsub₂ hc2 hcx
          exact Finset.disjoint_left.mp hdisj hx1 hx2'
    rcases lift1 hx1 hx with hbad | hgood
    · exact (hbad hx).elim
    · exact hgood
  · apply h2 x
    have lift2 : ∀ {a b : V}, a ∈ S₂ → Relation.TransGen H.Adj a b →
        Relation.TransGen (deleteArcs (restrictDigraph G S₂) F₂).Adj a b := by
      intro a b ha hab
      induction hab with
      | single h =>
        rename_i b
        have hb2 : b ∈ S₂ := transGen_stays_in_right hno hsub₂ ha (Relation.TransGen.single h)
        refine Relation.TransGen.single ⟨⟨ha, hb2, h.1.2.2⟩, ?_⟩
        intro hf2
        exact h.2 (Finset.mem_union_left _ (Finset.mem_union_right _ hf2))
      | tail hab' hlast ih =>
        rename_i b c
        have hb2 : b ∈ S₂ := transGen_stays_in_right hno hsub₂ ha hab'
        have hc2 : c ∈ S₂ :=
          transGen_stays_in_right hno hsub₂ hb2 (Relation.TransGen.single hlast)
        refine Relation.TransGen.tail ih ⟨⟨hb2, hc2, hlast.1.2.2⟩, ?_⟩
        intro hf2
        exact hlast.2 (Finset.mem_union_left _ (Finset.mem_union_right _ hf2))
    exact lift2 hx2 hx

private lemma exists_fas_subset {V : Type*} (G : Digraph V) (hG : IsThreeFree G) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ F : Finset (V × V),
        2 * F.card ≤ (ordNonEdges G S).card ∧
        IsAcyclic (deleteArcs (restrictDigraph G S) F) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard
    by_cases hS : S.Nonempty
    · by_cases hsink : ∃ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w
      · obtain ⟨v, hvS, hvsink⟩ := hsink
        have hlt : (S.erase v).card < n := by
          rw [Finset.card_erase_of_mem hvS, hcard]
          exact Nat.sub_lt (hcard ▸ hS.card_pos) Nat.one_pos
        obtain ⟨F, hFcard, hFacyc⟩ := ih _ hlt (S.erase v) rfl
        refine ⟨F, hFcard.trans (Finset.card_le_card (ordNonEdges_mono G (Finset.erase_subset v S))),
          ?_⟩
        have hunion : S = S.erase v ∪ {v} := (Finset.insert_erase hvS).symm.trans (by
          rw [Finset.union_comm, Finset.singleton_union])
        have hdisj : Disjoint (S.erase v) {v} := Finset.disjoint_singleton_right.mpr
          (Finset.notMem_erase v S)
        have h2 : IsAcyclic (deleteArcs (restrictDigraph G {v}) ∅) := by
          intro x hx
          obtain ⟨y, hy, -⟩ := Relation.TransGen.head'_iff.mp hx
          have hx_eq : x = v := Finset.mem_singleton.mp hy.1.1
          have hy_eq : y = v := Finset.mem_singleton.mp hy.1.2.1
          rw [hx_eq, hy_eq] at hy
          exact hG.1 v hy.1.2.2
        have hB : ∀ u ∈ ({v} : Finset V), ∀ w ∈ S.erase v, G.Adj u w → (u, w) ∈ (∅ : Finset (V × V)) := by
          intro u hu w hw hadj
          rw [Finset.mem_singleton.mp hu] at hadj
          exact (hvsink w (Finset.mem_of_mem_erase hw) hadj).elim
        have hres := isAcyclic_of_partition G hdisj hB hFacyc h2
        rw [← hunion, Finset.union_empty, Finset.union_empty] at hres
        exact hres
      · push Not at hsink
        -- Every vertex in S has an out-neighbor in S.
        let A : V → Finset V := fun v => S.filter (fun u => G.Adj u v)
        let B : V → Finset V := fun v => S.filter (fun w => G.Adj v w)
        let C : V → Finset V := fun v => S.filter (fun u => isNonEdge G v u)
        let V₁ : V → Finset V := fun v => S \ B v
        let backArcs : V → Finset (V × V) :=
          fun v => (B v ×ˢ V₁ v).filter (fun p => G.Adj p.1 p.2)
        have hback_eq : ∀ v ∈ S, backArcs v = (B v ×ˢ C v).filter (fun p => G.Adj p.1 p.2) := by
          intro v hvS
          ext ⟨b, c⟩
          simp only [backArcs, B, C, V₁, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨⟨hbS, hvb⟩, ⟨hcS, hnotB⟩⟩, hbc⟩
            refine ⟨⟨⟨hbS, hvb⟩, ⟨hcS, ?_, ?_, ?_⟩⟩, hbc⟩
            · rintro rfl
              exact hG.2.1 v b hvb hbc
            · intro hvc
              exact hnotB ⟨hcS, hvc⟩
            · intro hcv
              exact hG.2.2 v b c hvb hbc hcv
          · rintro ⟨⟨⟨hbS, hvb⟩, ⟨hcS, -, hnotvc, -⟩⟩, hbc⟩
            exact ⟨⟨⟨hbS, hvb⟩, ⟨hcS, fun h => hnotvc h.2⟩⟩, hbc⟩
        -- Double counting: sum_{v ∈ S} |backArcs v| = sum_{v ∈ S} |(A v ×ˢ B v).filter isNonEdge|.
        let T : Finset (V × V × V) :=
          (S ×ˢ (S ×ˢ S)).filter (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ isNonEdge G t.1 t.2.2)
        have hsum_lhs : ∑ v ∈ S, (backArcs v).card = T.card := by
          have hfiber :
              T.card = ∑ v ∈ S, (T.filter (fun t => t.1 = v)).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext ⟨a, b, c⟩
              simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_product]
              constructor
              · intro h; exact ⟨a, h.1.1, h, rfl⟩
              · rintro ⟨_, _, h, _⟩; exact h
            · intro x _ y _ hxy
              simp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro t ht1 ht2
              exact hxy ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
          rw [hfiber]
          refine Finset.sum_congr rfl fun v hvS => ?_
          rw [hback_eq v hvS]
          refine Finset.card_bij (fun p _ => (v, p.1, p.2)) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, B, C, T] at hp ⊢
            exact ⟨⟨⟨hvS, hp.1.1.1, hp.1.2.1⟩, hp.1.1.2, hp.2, hp.1.2.2⟩, trivial⟩
          · intro p₁ _ p₂ _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.2.1 h.2.2
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_product, T] at ht
            refine ⟨(t.2.1, t.2.2), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_product, B, C]
              rw [← ht.2]
              exact ⟨⟨⟨ht.1.1.2.1, ht.1.2.1⟩, ⟨ht.1.1.2.2, ht.1.2.2.2⟩⟩, ht.1.2.2.1⟩
            · rcases t with ⟨a, b, c⟩
              simp only [Prod.mk.injEq] at ht ⊢
              exact ⟨ht.2.symm, trivial⟩
        have hsum_rhs : ∑ v ∈ S, (crossNonEdges G (A v) (B v)).card = T.card := by
          have hfiber :
              T.card = ∑ v ∈ S, (T.filter (fun t => t.2.1 = v)).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext ⟨a, b, c⟩
              simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_product]
              constructor
              · intro h; exact ⟨b, h.1.2.1, h, rfl⟩
              · rintro ⟨_, _, h, _⟩; exact h
            · intro x _ y _ hxy
              simp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro t ht1 ht2
              exact hxy ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
          rw [hfiber]
          refine Finset.sum_congr rfl fun v hvS => ?_
          refine Finset.card_bij (fun p _ => (p.1, v, p.2)) ?_ ?_ ?_
          · intro p hp
            simp only [crossNonEdges, Finset.mem_filter, Finset.mem_product, A, B, T] at hp ⊢
            exact ⟨⟨⟨hp.1.1.1, hvS, hp.1.2.1⟩, hp.1.1.2, hp.1.2.2, hp.2⟩, trivial⟩
          · intro p₁ _ p₂ _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 h.2.2
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_product, T] at ht
            refine ⟨(t.1, t.2.2), ?_, ?_⟩
            · simp only [crossNonEdges, Finset.mem_filter, Finset.mem_product, A, B]
              rw [← ht.2]
              exact ⟨⟨⟨ht.1.1.1, ht.1.2.1⟩, ⟨ht.1.1.2.2, ht.1.2.2.1⟩⟩, ht.1.2.2.2⟩
            · rcases t with ⟨a, b, c⟩
              simp only [Prod.mk.injEq] at ht ⊢
              exact ⟨trivial, ht.2.symm, trivial⟩
        have hle_sum :
            ∑ v ∈ S, (backArcs v).card ≤ ∑ v ∈ S, (crossNonEdges G (V₁ v) (B v)).card := by
          rw [hsum_lhs, ← hsum_rhs]
          refine Finset.sum_le_sum fun v _ => Finset.card_le_card ?_
          intro p hp
          simp only [crossNonEdges, Finset.mem_filter, Finset.mem_product, A, B, V₁,
            Finset.mem_sdiff] at hp ⊢
          refine ⟨⟨⟨hp.1.1.1, fun h => hG.2.1 _ _ hp.1.1.2 h.2⟩, hp.1.2⟩, hp.2⟩
        obtain ⟨v, hvS, hvle⟩ : ∃ v ∈ S, (backArcs v).card ≤ (crossNonEdges G (V₁ v) (B v)).card := by
          by_contra hcon
          push Not at hcon
          have hlt := Finset.sum_lt_sum_of_nonempty hS hcon
          omega
        -- Check that V₁ v and B v are both strictly smaller than S.
        have hBsub : B v ⊆ S := Finset.filter_subset _ _
        have hBne : (B v).Nonempty := by
          obtain ⟨w, hwS, hvw⟩ := hsink v hvS
          exact ⟨w, Finset.mem_filter.mpr ⟨hwS, hvw⟩⟩
        have hv_notB : v ∉ B v := by
          simp only [B, Finset.mem_filter, not_and]
          intro _
          exact hG.1 v
        have hV₁_lt : (V₁ v).card < n := by
          have : (V₁ v).card < S.card := by
            rw [Finset.card_sdiff_of_subset hBsub]
            exact Nat.sub_lt hS.card_pos hBne.card_pos
          omega
        have hB_lt : (B v).card < n := by
          have hss : B v ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, fun heq => hv_notB (heq ▸ hvS)⟩
          have := Finset.card_lt_card hss
          omega
        obtain ⟨F₁, hF₁card, hF₁acyc⟩ := ih _ hV₁_lt (V₁ v) rfl
        obtain ⟨F₂, hF₂card, hF₂acyc⟩ := ih _ hB_lt (B v) rfl
        have hdisj : Disjoint (V₁ v) (B v) := Finset.sdiff_disjoint
        have hunion : V₁ v ∪ B v = S := Finset.sdiff_union_of_subset hBsub
        refine ⟨F₁ ∪ F₂ ∪ backArcs v, ?_, ?_⟩
        · have hcard_u : (F₁ ∪ F₂ ∪ backArcs v).card ≤ F₁.card + F₂.card + (backArcs v).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          have hne_u := card_ordNonEdges_union G hdisj
          rw [hunion] at hne_u
          omega
        · have hBcov : ∀ u ∈ B v, ∀ w ∈ V₁ v, G.Adj u w → (u, w) ∈ backArcs v := by
            intro u hu w hw hadj
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hw⟩, hadj⟩
          have hres := isAcyclic_of_partition G hdisj hBcov hF₁acyc hF₂acyc
          rw [hunion] at hres
          exact hres
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      refine ⟨∅, by simp, ?_⟩
      intro v hv
      obtain ⟨w, hw, -⟩ := Relation.TransGen.head'_iff.mp hv
      exact Finset.notMem_empty v hw.1.1

private lemma card_ordNonEdges_univ {V : Type*} [Fintype V] (G : Digraph V) :
    (ordNonEdges G Finset.univ).card = 2 * nonEdgeCount G := by
  have hmem : ∀ u v : V,
      s(u, v) ∈ (G.toSimpleGraphInclusiveᶜ).edgeSet ↔ isNonEdge G u v := by
    intro u v
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj, isNonEdge, not_and, not_or]
    constructor
    · rintro ⟨hne, h⟩
      exact ⟨hne, h hne⟩
    · rintro ⟨hne, h1, h2⟩
      exact ⟨hne, fun _ => ⟨h1, h2⟩⟩
  have hcard_eq : nonEdgeCount G = (G.toSimpleGraphInclusiveᶜ).edgeFinset.card := by
    rw [nonEdgeCount, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [hcard_eq]
  have hsum :
      (ordNonEdges G Finset.univ).card =
        ∑ e ∈ (G.toSimpleGraphInclusiveᶜ).edgeFinset,
          ((ordNonEdges G Finset.univ).filter (fun p => s(p.1, p.2) = e)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        ordNonEdges, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨s(u, v), (hmem u v).mpr h, h, rfl⟩
      · rintro ⟨_, _, h, _⟩
        exact h
    · intro e₁ _ e₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  rw [hsum]
  have htwo :
      ∀ e ∈ (G.toSimpleGraphInclusiveᶜ).edgeFinset,
        ((ordNonEdges G Finset.univ).filter (fun p => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : isNonEdge G u v := (hmem u v).mp (SimpleGraph.mem_edgeFinset.mp he)
      have hpair :
          (ordNonEdges G Finset.univ).filter (fun p => s(p.1, p.2) = s(u, v)) =
            {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, ordNonEdges, Finset.mem_product, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩
          exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨isNonEdge_symm huv, Or.inr ⟨rfl, rfl⟩⟩
      rw [hpair, Finset.card_pair]
      intro h
      exact huv.1 (Prod.mk.inj h).1
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

end Proof

/-- If $G$ is $3$-free, then $\beta(G) \le \gamma(G)$ [CSS08, 1.1]. -/
theorem chudnovsky_seymour_sullivan.variants.le_gamma {V : Type} [Fintype V] (G : Digraph V)
    (hG : IsThreeFree G) :
    ∃ F : Finset (V × V), F.card ≤ nonEdgeCount G ∧ IsAcyclic (deleteArcs G F) := by
  classical
  obtain ⟨F, hFcard, hFacyc⟩ := exists_fas_subset G hG (Fintype.card V) Finset.univ rfl
  refine ⟨F, ?_, ?_⟩
  · have h2 := card_ordNonEdges_univ G
    omega
  · intro v hv
    apply hFacyc v
    have hlift : ∀ {a b : V}, Relation.TransGen (deleteArcs G F).Adj a b →
        Relation.TransGen (deleteArcs (restrictDigraph G Finset.univ) F).Adj a b := by
      intro a b hab
      induction hab with
      | single h =>
        exact Relation.TransGen.single ⟨⟨Finset.mem_univ _, Finset.mem_univ _, h.1⟩, h.2⟩
      | tail _ h ih =>
        exact Relation.TransGen.tail ih ⟨⟨Finset.mem_univ _, Finset.mem_univ _, h.1⟩, h.2⟩
    exact hlift hv

end ChudnovskySeymourSullivan
