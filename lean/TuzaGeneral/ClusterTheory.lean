import TuzaGeneral.Basic

/-!
# Generalized Arbitrary-Core Cluster Reducibility & Full-Link Clearing for General Graphs

Extends `TuzaGeneral.Basic` with:
1. `general_cluster_reducibility`: arbitrary interior core `C : List (Fin n)` (unifies
   1-vertex `N[v]`, 2-vertex `N[{u,v}]`, 3-vertex `{G1244, K5-e, G1244}`, and
   4/5-vertex `{w} ∪ I_heavy` reductions for unrestricted general graphs).
2. `full_link_clearing_lemma`: if `|E(H_v)| ≤ 2 * |P|` for an edge-disjoint triangle
   packing `P` inside `G[N[v]]`, deleting `E(H_v)` reduces Tuza's Conjecture (1-line
   elimination of `W_4` at `d = 5`).
3. `deg7_cap_with_deg6_nbr`: arithmetic bound `n7 + n56 + 4 ≤ d` when a `V_6` neighbor is present.
-/

namespace TuzaGeneral
namespace SGraph

theorem general_cluster_reducibility (G : SGraph n) (C : List (Fin n))
    (T : List (Tri n)) (Y : List (Edge n))
    (hTne : T.length ≥ 1)
    (hT : G.IsTriPacking T)
    (hYG : ∀ e ∈ Y, G.hasEdge e = true)
    (hYlen : Y.length ≤ 2 * T.length)
    (hBoundary : ∀ s ∈ T, ∀ e ∈ triEdges s,
      (e.u ∉ C ∧ e.v ∉ C) → e ∈ Y)
    (hInterior : ∀ t : Tri n, G.hasTri t = true →
      (∃ s ∈ T, ∃ e ∈ triEdges s, e ∈ triEdges t ∧ (e.u ∈ C ∨ e.v ∈ C)) →
      hitsTri Y t = true) :
    (G.delEdges Y).numEdges < G.numEdges ∧
    ((G.delEdges Y).tau ≤ 2 * (G.delEdges Y).nu → G.tau ≤ 2 * G.nu) := by
  have hBlock : ∀ t : Tri n, G.hasTri t = true →
      (∃ s ∈ T, sharesEdge t s = true) → hitsTri Y t = true := by
    intro t ht ⟨s, hsT, hsh⟩
    rw [sharesEdge_iff] at hsh
    rcases hsh with ⟨e, het, hes⟩
    by_cases hint : e.u ∈ C ∨ e.v ∈ C
    · exact hInterior t ht ⟨s, hsT, e, hes, het, hint⟩
    · have hbnd : e.u ∉ C ∧ e.v ∉ C :=
        ⟨fun hu => hint (Or.inl hu), fun hv => hint (Or.inr hv)⟩
      exact (hitsTri_iff Y t).mpr ⟨e, het, hBoundary s hsT e hes hbnd⟩
  have hres := general_packing_transversal_reduction G T Y hTne hT hYG hYlen hBlock
  exact ⟨hres.2.2.1, hres.2.2.2⟩

theorem full_link_clearing_lemma (G : SGraph n) (v : Fin n)
    (T : List (Tri n)) (Y : List (Edge n))
    (hTne : T.length ≥ 1)
    (hT : G.IsTriPacking T)
    (hYG : ∀ e ∈ Y, G.hasEdge e = true)
    (hYlen : Y.length ≤ 2 * T.length)
    (hLinkEdgesInY : ∀ e : Edge n, G.hasEdge e = true →
      G.adj v e.u = true → G.adj v e.v = true → e ∈ Y)
    (hTInNv : ∀ s ∈ T, ∀ e ∈ triEdges s,
      (e.u ≠ v ∧ e.v ≠ v) → G.adj v e.u = true ∧ G.adj v e.v = true) :
    (G.delEdges Y).numEdges < G.numEdges ∧
    ((G.delEdges Y).tau ≤ 2 * (G.delEdges Y).nu → G.tau ≤ 2 * G.nu) := by
  refine general_cluster_reducibility G [v] T Y hTne hT hYG hYlen ?_ ?_
  · intro s hsT e he ⟨hu, hv⟩
    have hu' : e.u ≠ v := fun h => hu (by simp [h])
    have hv' : e.v ≠ v := fun h => hv (by simp [h])
    have hadj := hTInNv s hsT e he ⟨hu', hv'⟩
    have hedge : G.hasEdge e = true := triEdges_hasEdge G s (hT.1 s hsT) e he
    exact hLinkEdgesInY e hedge hadj.1 hadj.2
  · intro t ht ⟨s, _, e, _, het, hinc⟩
    have hv_in_t : v = t.a ∨ v = t.b ∨ v = t.c := by
      have he_eq : e = Edge.mk t.a t.b t.hab ∨ e = Edge.mk t.a t.c (Nat.lt_trans t.hab t.hbc) ∨
          e = Edge.mk t.b t.c t.hbc := by
        simpa [triEdges] using het
      rcases hinc with hu | hv
      · have huv : e.u = v := by simpa using hu
        rcases he_eq with rfl | rfl | rfl
        · exact Or.inl huv.symm
        · exact Or.inl huv.symm
        · exact Or.inr (Or.inl huv.symm)
      · have hvv : e.v = v := by simpa using hv
        rcases he_eq with rfl | rfl | rfl
        · exact Or.inr (Or.inl hvv.symm)
        · exact Or.inr (Or.inr hvv.symm)
        · exact Or.inr (Or.inr hvv.symm)
    have ht_adj : (G.adj t.a t.b = true ∧ G.adj t.a t.c = true) ∧ G.adj t.b t.c = true := by
      simpa [hasTri, Bool.and_eq_true] using ht
    rcases hv_in_t with rfl | rfl | rfl
    · let eOpp : Edge n := Edge.mk t.b t.c t.hbc
      have heOppG : G.hasEdge eOpp = true := ht_adj.2
      have heOppY : eOpp ∈ Y := hLinkEdgesInY eOpp heOppG ht_adj.1.1 ht_adj.1.2
      exact (hitsTri_iff Y t).mpr ⟨eOpp, by simp [triEdges, eOpp], heOppY⟩
    · let eOpp : Edge n := Edge.mk t.a t.c (Nat.lt_trans t.hab t.hbc)
      have heOppG : G.hasEdge eOpp = true := ht_adj.1.2
      have heOppY : eOpp ∈ Y := hLinkEdgesInY eOpp heOppG (G.symm t.a t.b ▸ ht_adj.1.1) ht_adj.2
      exact (hitsTri_iff Y t).mpr ⟨eOpp, by simp [triEdges, eOpp], heOppY⟩
    · let eOpp : Edge n := Edge.mk t.a t.b t.hab
      have heOppG : G.hasEdge eOpp = true := ht_adj.1.1
      have heOppY : eOpp ∈ Y :=
        hLinkEdgesInY eOpp heOppG (G.symm t.a t.c ▸ ht_adj.1.2) (G.symm t.b t.c ▸ ht_adj.2)
      exact (hitsTri_iff Y t).mpr ⟨eOpp, by simp [triEdges, eOpp], heOppY⟩

theorem deg7_cap_with_deg6_nbr (d n56 n7 n8_forced : Nat)
    (hsum : n56 + n7 + n8_forced ≤ d)
    (hforced : 4 ≤ n8_forced) :
    n7 + n56 + 4 ≤ d := by
  omega

end SGraph
end TuzaGeneral
