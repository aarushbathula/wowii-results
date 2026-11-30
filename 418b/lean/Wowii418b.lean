import Mathlib

/-!
# Written on the Wall II (Graffiti.pc), Conjecture 418b

For a connected graph `G` on `n > 3` vertices and `A` its set of minimum-degree vertices,
`i(G) ≤ α(G[V - A]) + |E(G[N(A)])| * p(G)`,
where `i` is the independent domination number, `α` the independence number, `N(A)` the union of
the open neighbourhoods of the vertices of `A`, and `p` the path covering number.

The proof works for every set `A` of vertices (`indepDomNum_le`).
-/

open Finset

namespace Wowii418b

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- `S` dominates `G`: every vertex is in `S` or has a neighbour in `S`. -/
def IsDominating (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- The independent domination number: least size of an independent dominating set. -/
noncomputable def indepDomNum (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ IsDominating G S ∧ S.card = k}

/-- A path cover: nonempty lists of vertices, consecutive vertices adjacent, such that every
vertex of `G` occurs in exactly one position of exactly one list. -/
def IsPathCover (G : SimpleGraph V) (ps : List (List V)) : Prop :=
  (∀ l ∈ ps, l ≠ [] ∧ l.IsChain G.Adj) ∧ ps.flatten.Nodup ∧ ∀ v, v ∈ ps.flatten

/-- The path covering number. -/
noncomputable def pathCoverNum (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ ps : List (List V), IsPathCover G ps ∧ ps.length = k}

/-- `N(A)`: the union of the open neighbourhoods of the vertices of `A`. -/
noncomputable def nbhd (G : SimpleGraph V) (A : Finset V) : Finset V := by
  classical exact univ.filter fun v => ∃ a ∈ A, G.Adj a v

/-- The vertices of minimum degree. -/
noncomputable def minDegreeVertices (G : SimpleGraph V) : Finset V := by
  classical exact univ.filter fun v => G.degree v = G.minDegree

/-- The number of edges of `G[N]`. -/
noncomputable def edgesIn (G : SimpleGraph V) (N : Finset V) : ℕ := by
  classical exact (G.induce (N : Set V)).edgeFinset.card

theorem mem_nbhd {G : SimpleGraph V} {A : Finset V} {v : V} :
    v ∈ nbhd G A ↔ ∃ a ∈ A, G.Adj a v := by
  classical simp [nbhd]

/-- Extend an independent set inside `B` to one that dominates `B`. -/
theorem exists_maximal (G : SimpleGraph V) {J B : Finset V} (hJB : J ⊆ B)
    (hJ : G.IsIndepSet (J : Set V)) :
    ∃ I, J ⊆ I ∧ I ⊆ B ∧ G.IsIndepSet (I : Set V) ∧ ∀ v ∈ B, v ∉ I → ∃ u ∈ I, G.Adj u v := by
  classical
  let F := B.powerset.filter fun I => J ⊆ I ∧ G.IsIndepSet (I : Set V)
  have hF : F.Nonempty := ⟨J, by simp [F, hJB, hJ]⟩
  obtain ⟨I, hI, hmax⟩ := F.exists_max_image Finset.card hF
  simp only [F, mem_filter, mem_powerset] at hI
  refine ⟨I, hI.2.1, hI.1, hI.2.2, fun v hvB hvI => ?_⟩
  by_contra hno
  push Not at hno
  have hins : insert v I ∈ F := by
    simp only [F, mem_filter, mem_powerset]
    refine ⟨insert_subset hvB hI.1, hI.2.1.trans (subset_insert _ _), ?_⟩
    rw [coe_insert]
    intro x hx y hy hxy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact fun h => hno y hy h.symm
    · exact hno x hx
    · exact hI.2.2 hx hy hxy
  have := hmax _ hins
  rw [card_insert_of_notMem hvI] at this
  omega

/-- An independent dominating set exists, so `indepDomNum` is attained. -/
theorem indepDomNum_attained (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ IsDominating G S ∧ S.card = indepDomNum G := by
  obtain ⟨I, -, -, hI, hd⟩ := exists_maximal G (J := ∅) (B := univ) (by simp) (by simp [SimpleGraph.IsIndepSet])
  have hne : {k | ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ IsDominating G S ∧ S.card = k}.Nonempty :=
    ⟨I.card, I, hI, fun v => by by_cases h : v ∈ I; exacts [Or.inl h, Or.inr (hd v (mem_univ _) h)], rfl⟩
  exact Nat.sInf_mem hne

/-- A path cover exists, so `pathCoverNum` is attained. -/
theorem pathCoverNum_attained (G : SimpleGraph V) :
    ∃ ps : List (List V), IsPathCover G ps ∧ ps.length = pathCoverNum G := by
  have hne : {k | ∃ ps : List (List V), IsPathCover G ps ∧ ps.length = k}.Nonempty := by
    refine ⟨_, (univ : Finset V).toList.map fun v => [v], ⟨?_, ?_, ?_⟩, rfl⟩
    · intro l hl
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
      simp
    · have : ((univ : Finset V).toList.map fun v => [v]).flatten = (univ : Finset V).toList := by
        induction (univ : Finset V).toList <;> simp_all
      rw [this]; exact nodup_toList _
    · intro v
      simp
  exact Nat.sInf_mem hne

section Counting

variable {G : SimpleGraph V} {W T : Finset V} {j : V}

/-- On a path, vertices of `W` (all of whose neighbours are in `T`) are separated by `T`. -/
theorem count_path (hdis : ∀ w ∈ W, w ∉ T) (hW : ∀ w ∈ W, ∀ y, G.Adj w y → y ∈ T) :
    ∀ (x : V) (l : List V), (x :: l).IsChain G.Adj →
      (x :: l).countP (· ∈ W) ≤ (x :: l).countP (· ∈ T) + if x ∈ W then 1 else 0 := by
  intro x l
  induction l generalizing x with
  | nil =>
    intro _
    by_cases h : x ∈ W <;> simp [h]
  | cons y l ih =>
    intro hch
    rw [List.isChain_cons_cons] at hch
    have h := ih y hch.2
    rw [List.countP_cons (l := y :: l), List.countP_cons (l := y :: l)]
    by_cases hx : x ∈ W
    · have hy : y ∈ T := hW x hx y hch.1
      have hyW : y ∉ W := fun h' => hdis y h' hy
      simp only [hx, hyW, hdis x hx, decide_true, decide_false, ite_true, ite_false] at h ⊢
      simp at h ⊢
      omega
    · by_cases hy : y ∈ W
      · have hxT : x ∈ T := hW y hy x hch.1.symm
        simp [hx, hy, hxT] at h ⊢
        omega
      · simp [hx, hy] at h ⊢
        omega

/-- If the path also contains a vertex `j` outside `W ∪ T`, one can save one. -/
theorem count_path_through (hdis : ∀ w ∈ W, w ∉ T) (hW : ∀ w ∈ W, ∀ y, G.Adj w y → y ∈ T)
    (hjT : j ∉ T) (hjW : j ∉ W) :
    ∀ (x : V) (l : List V), (x :: l).IsChain G.Adj → j ∈ x :: l →
      (x :: l).countP (· ∈ W) + (if x ∈ T then 1 else 0) ≤ (x :: l).countP (· ∈ T) := by
  intro x l
  induction l generalizing x with
  | nil =>
    intro _ hj
    obtain rfl : j = x := by simpa using hj
    simp [hjT, hjW]
  | cons y l ih =>
    intro hch hj
    have hch' := hch
    rw [List.isChain_cons_cons] at hch
    by_cases hxj : x = j
    · subst hxj
      have hyW : y ∉ W := fun h => hjT (hW y h x hch.1.symm)
      have h := count_path hdis hW y l hch.2
      rw [List.countP_cons (l := y :: l), List.countP_cons (l := y :: l)]
      simp [hjT, hjW, hyW] at h ⊢
      omega
    · have hj' : j ∈ y :: l := by
        rcases List.mem_cons.mp hj with h | h
        · exact absurd h.symm hxj
        · exact h
      have h := ih y hch.2 hj'
      rw [List.countP_cons (l := y :: l), List.countP_cons (l := y :: l)]
      by_cases hx : x ∈ W
      · have hy : y ∈ T := hW x hx y hch.1
        simp [hx, hy, hdis x hx] at h ⊢
        omega
      · by_cases hxT : x ∈ T
        · simp [hx, hxT] at h ⊢
          omega
        · simp [hx, hxT] at h ⊢
          omega

theorem count_cover (hdis : ∀ w ∈ W, w ∉ T) (hW : ∀ w ∈ W, ∀ y, G.Adj w y → y ∈ T)
    (hjT : j ∉ T) (hjW : j ∉ W) :
    ∀ ps : List (List V), (∀ l ∈ ps, l ≠ [] ∧ l.IsChain G.Adj) →
      ps.flatten.countP (· ∈ W) + (if j ∈ ps.flatten then 1 else 0)
        ≤ ps.flatten.countP (· ∈ T) + ps.length := by
  intro ps
  induction ps with
  | nil => intro _; simp
  | cons l ps ih =>
    intro h
    have hrest := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
    obtain ⟨hne, hch⟩ := h l List.mem_cons_self
    obtain ⟨x, m, rfl⟩ := List.exists_cons_of_ne_nil hne
    have h1 := count_path hdis hW x m hch
    rw [List.flatten_cons, List.countP_append, List.countP_append, List.length_cons]
    by_cases hjl : j ∈ x :: m
    · have h2 := count_path_through hdis hW hjT hjW x m hch hjl
      have h3 : j ∈ (x :: m) ++ ps.flatten := List.mem_append_left _ hjl
      rw [ite_eq_left h3]
      omega
    · have h3 : j ∈ (x :: m) ++ ps.flatten ↔ j ∈ ps.flatten :=
        List.mem_append.trans (or_iff_right hjl)
      have h4 : (if x ∈ W then 1 else 0) ≤ 1 := by split_ifs <;> omega
      simp only [h3]
      omega

theorem countP_eq_card {L : List V} (hnd : L.Nodup) (hall : ∀ v, v ∈ L) (S : Finset V) :
    L.countP (· ∈ S) = S.card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext v
  simp [hall]

/-- The separator bound `|W| + 1 ≤ |T| + p(G)`. -/
theorem card_add_one_le (hdis : ∀ w ∈ W, w ∉ T) (hW : ∀ w ∈ W, ∀ y, G.Adj w y → y ∈ T)
    (hjT : j ∉ T) (hjW : j ∉ W) : W.card + 1 ≤ T.card + pathCoverNum G := by
  obtain ⟨ps, ⟨hch, hnd, hall⟩, hlen⟩ := pathCoverNum_attained G
  have h := count_cover hdis hW hjT hjW ps hch
  rw [countP_eq_card hnd hall, countP_eq_card hnd hall, ite_eq_left (hall j), hlen] at h
  exact h

end Counting

theorem one_le_pathCoverNum [Nonempty V] (G : SimpleGraph V) : 1 ≤ pathCoverNum G := by
  obtain ⟨ps, ⟨-, -, hall⟩, hlen⟩ := pathCoverNum_attained G
  rw [← hlen]
  rcases ps with _ | ⟨l, ps⟩
  · simpa using hall (Classical.arbitrary V)
  · simp

theorem card_le_indepNum_induce (G : SimpleGraph V) {I B : Finset V} (hIB : I ⊆ B)
    (hI : G.IsIndepSet (I : Set V)) : I.card ≤ (G.induce (B : Set V)).indepNum := by
  classical
  let I' : Finset (B : Set V) := I.subtype (· ∈ (B : Set V))
  have hcard : I'.card = I.card := by
    rw [Finset.card_subtype, filter_true_of_mem]
    intro x hx
    exact mem_coe.mpr (hIB hx)
  rw [← hcard]
  apply SimpleGraph.IsIndepSet.card_le_indepNum
  intro x hx y hy hxy
  have hx' : x.1 ∈ I := by simpa [I'] using hx
  have hy' : y.1 ∈ I := by simpa [I'] using hy
  exact hI hx' hy' fun h => hxy (Subtype.ext h)

theorem card_le_edgesIn (G : SimpleGraph V) {N : Finset V} {F : Finset (Sym2 V)}
    (hF : ∀ x y, s(x, y) ∈ F → G.Adj x y ∧ x ∈ N ∧ y ∈ N) : F.card ≤ edgesIn G N := by
  classical
  have hsub : F ⊆ (G.induce (N : Set V)).edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hadj, hx, hy⟩ := hF x y he
      refine mem_image.mpr ⟨s(⟨x, mem_coe.mpr hx⟩, ⟨y, mem_coe.mpr hy⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hadj
  have h := (card_le_card hsub).trans card_image_le
  unfold edgesIn
  convert h

/-- **The inequality for an arbitrary vertex set `A`.** -/
theorem indepDomNum_le (G : SimpleGraph V) (hc : G.Connected) (hn : 1 < Fintype.card V)
    (A : Finset V) :
    indepDomNum G ≤ (G.induce ((Aᶜ : Finset V) : Set V)).indepNum
      + edgesIn G (nbhd G A) * pathCoverNum G := by
  classical
  have : Nonempty V := hc.nonempty
  set N := nbhd G A with hN
  -- the maximal independent sets J ⊆ I and W
  obtain ⟨J, -, hJsub, hJ, hJmax⟩ :=
    exists_maximal G (J := ∅) (B := N ∩ Aᶜ) (by simp) (by simp [SimpleGraph.IsIndepSet])
  obtain ⟨I, hJI, hIsub, hI, hImax⟩ :=
    exists_maximal G (J := J) (B := Aᶜ) (hJsub.trans inter_subset_right) hJ
  let U := A.filter fun a => ∀ u ∈ I, ¬ G.Adj u a
  obtain ⟨W, -, hWsub, hW, hWmax⟩ :=
    exists_maximal G (J := ∅) (B := U) (by simp) (by simp [SimpleGraph.IsIndepSet])
  have hWA : ∀ w ∈ W, w ∈ A := fun w hw => (mem_filter.mp (hWsub hw)).1
  have hWI : ∀ w ∈ W, ∀ u ∈ I, ¬ G.Adj u w := fun w hw => (mem_filter.mp (hWsub hw)).2
  have hIA : ∀ u ∈ I, u ∉ A := fun u hu => mem_compl.mp (hIsub hu)
  -- I ∪ W is an independent dominating set
  have hind : G.IsIndepSet ((I ∪ W : Finset V) : Set V) := by
    rw [coe_union]
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hI hx hy hxy
    · exact hWI y hy x hx
    · exact fun h => hWI x hx y hy h.symm
    · exact hW hx hy hxy
  have hdom : IsDominating G (I ∪ W) := by
    intro v
    by_cases hvA : v ∈ A
    · by_cases hvU : v ∈ U
      · by_cases hvW : v ∈ W
        · exact Or.inl (mem_union_right _ hvW)
        · obtain ⟨u, hu, hadj⟩ := hWmax v hvU hvW
          exact Or.inr ⟨u, mem_union_right _ hu, hadj⟩
      · have : ∃ u ∈ I, G.Adj u v := by
          by_contra hno
          push Not at hno
          exact hvU (mem_filter.mpr ⟨hvA, hno⟩)
        obtain ⟨u, hu, hadj⟩ := this
        exact Or.inr ⟨u, mem_union_left _ hu, hadj⟩
    · by_cases hvI : v ∈ I
      · exact Or.inl (mem_union_left _ hvI)
      · obtain ⟨u, hu, hadj⟩ := hImax v (mem_compl.mpr hvA) hvI
        exact Or.inr ⟨u, mem_union_left _ hu, hadj⟩
  have hi' : indepDomNum G ≤ (I ∪ W).card := Nat.sInf_le ⟨I ∪ W, hind, hdom, rfl⟩
  have hi : indepDomNum G ≤ I.card + W.card := hi'.trans (card_union_le _ _)
  have hα := card_le_indepNum_induce G hIsub hI
  -- counting edges of G[N]
  let T := (N ∩ Aᶜ) \ J
  let W₁ := W.filter fun w => ∃ a ∈ A, G.Adj w a
  let W₀ := W.filter fun w => ¬ ∃ a ∈ A, G.Adj w a
  have hWcard : W₁.card + W₀.card = W.card := card_filter_add_card_filter_not _
  have hTJ : ∀ t ∈ T, ∃ u ∈ J, G.Adj u t := fun t ht =>
    hJmax t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2
  have hTN : ∀ t ∈ T, t ∈ N ∧ t ∉ A := fun t ht => by
    have := mem_inter.mp (mem_sdiff.mp ht).1
    exact ⟨this.1, mem_compl.mp this.2⟩
  have hJN : ∀ u ∈ J, u ∈ N ∧ u ∉ A := fun u hu => by
    have := mem_inter.mp (hJsub hu)
    exact ⟨this.1, mem_compl.mp this.2⟩
  let f : V → V := fun t => if h : ∃ u ∈ J, G.Adj u t then h.choose else t
  have hf : ∀ t ∈ T, f t ∈ J ∧ G.Adj (f t) t := fun t ht => by
    have h := hTJ t ht
    simp only [f, dite_eq_left h]
    exact h.choose_spec
  let g : V → V := fun w => if h : ∃ a ∈ A, G.Adj w a then h.choose else w
  have hg : ∀ w ∈ W₁, g w ∈ A ∧ G.Adj w (g w) := fun w hw => by
    have h := (mem_filter.mp hw).2
    simp only [g, dite_eq_left h]
    exact h.choose_spec
  have hW₁W : ∀ w ∈ W₁, w ∈ W := fun w hw => (mem_filter.mp hw).1
  let E₁ := T.image fun t => s(f t, t)
  let E₂ := W₁.image fun w => s(w, g w)
  have hE₁ : E₁.card = T.card := by
    apply card_image_of_injOn
    intro t ht t' ht' h
    rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (h ▸ (hf t ht).1) (mem_sdiff.mp ht').2
  have hE₂ : E₂.card = W₁.card := by
    apply card_image_of_injOn
    intro w hw w' hw' h
    rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · have hadj := (hg w' hw').2
      rw [← h] at hadj
      exact absurd hadj (hW (hW₁W w' hw') (hW₁W w hw) hadj.ne)
  have hdisj : Disjoint E₁ E₂ := by
    rw [disjoint_left]
    intro e he₁ he₂
    obtain ⟨t, ht, rfl⟩ := mem_image.mp he₁
    obtain ⟨w, hw, h⟩ := mem_image.mp he₂
    have hwA := hWA w (hW₁W w hw)
    rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
    · exact (hJN _ (hf t ht).1).2 (h ▸ hwA)
    · exact (hTN t ht).2 (h ▸ hwA)
  have hedges : T.card + W₁.card ≤ edgesIn G N := by
    rw [← hE₁, ← hE₂, ← card_union_of_disjoint hdisj]
    apply card_le_edgesIn
    intro x y hxy
    rcases mem_union.mp hxy with h | h
    · obtain ⟨t, ht, h⟩ := mem_image.mp h
      have h1 := hf t ht
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1.2, (hJN _ h1.1).1, (hTN _ ht).1⟩
      · exact ⟨h1.2.symm, (hTN _ ht).1, (hJN _ h1.1).1⟩
    · obtain ⟨w, hw, h⟩ := mem_image.mp h
      have h1 := hg w hw
      have hwN : w ∈ N := mem_nbhd.mpr ⟨g w, h1.1, h1.2.symm⟩
      have hgN : g w ∈ N := mem_nbhd.mpr ⟨w, hWA w (hW₁W w hw), h1.2⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1.2, hwN, hgN⟩
      · exact ⟨h1.2.symm, hgN, hwN⟩
  -- the vertices of W₀
  have hW₀ : ∀ w ∈ W₀, ∀ y, G.Adj w y → y ∈ T := by
    intro w hw y hy
    obtain ⟨hwW, hno⟩ := mem_filter.mp hw
    have hyA : y ∉ A := fun h => hno ⟨y, h, hy⟩
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_nbhd.mpr ⟨w, hWA w hwW, hy⟩, mem_compl.mpr hyA⟩, ?_⟩
    exact fun hyJ => hWI w hwW y (hJI hyJ) hy.symm
  have hp := one_le_pathCoverNum G
  have hmain : W.card ≤ edgesIn G N * pathCoverNum G := by
    rcases W₀.eq_empty_or_nonempty with h0 | ⟨w, hw⟩
    · have : W.card ≤ edgesIn G N := by
        rw [← hWcard, h0, card_empty]; omega
      exact this.trans (Nat.le_mul_of_pos_right _ hp)
    · obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card hn w
      have hnb : ∃ y, G.Adj w y := by
        obtain ⟨q⟩ := hc.preconnected w z
        cases q with
        | nil => exact absurd rfl hz
        | cons h _ => exact ⟨_, h⟩
      obtain ⟨y, hy⟩ := hnb
      have hyT := hW₀ w hw y hy
      obtain ⟨j, hjJ, -⟩ := hTJ y hyT
      have hjT : j ∉ T := fun h => (mem_sdiff.mp h).2 hjJ
      have hjW : j ∉ W₀ := fun h => (hJN j hjJ).2 (hWA j (mem_filter.mp h).1)
      have hdis : ∀ w ∈ W₀, w ∉ T := fun w hw h => (hTN w h).2 (hWA w (mem_filter.mp hw).1)
      have hsep := card_add_one_le hdis hW₀ hjT hjW
      have hTpos : 1 ≤ T.card := card_pos.mpr ⟨y, hyT⟩
      have he : 1 ≤ edgesIn G N := by omega
      have h1 : W.card + 1 ≤ edgesIn G N + pathCoverNum G := by omega
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le he
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hp
      rw [ha, hb] at h1 ⊢
      nlinarith [Nat.zero_le (a * b)]
  omega

/-- **Written on the Wall II, Conjecture 418b.** -/
theorem conjecture418b (G : SimpleGraph V) (hc : G.Connected) (hn : 3 < Fintype.card V) :
    indepDomNum G ≤ (G.induce (((minDegreeVertices G)ᶜ : Finset V) : Set V)).indepNum
      + edgesIn G (nbhd G (minDegreeVertices G)) * pathCoverNum G :=
  indepDomNum_le G hc (by omega) _

end Wowii418b

#print axioms Wowii418b.conjecture418b
