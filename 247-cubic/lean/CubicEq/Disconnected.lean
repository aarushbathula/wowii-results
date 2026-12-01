import CubicEq.Classify
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! The theorem for cubic graphs that need not be connected: both parameters add over components. -/

set_option linter.unusedSectionVars false

namespace CubicEq

open Classical in
/-- Restriction of a list to a fibre. -/
noncomputable def restrict {V C : Type*} (f : V → C) (c : C) (l : List V) : List {v // f v = c} :=
  l.filterMap fun v => if h : f v = c then some ⟨v, h⟩ else none

section

variable {V C : Type*} (f : V → C) (c : C)

theorem mem_restrict {l : List V} {v : {v // f v = c}} : v ∈ restrict f c l ↔ v.1 ∈ l := by
  classical
  simp only [restrict, List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, h⟩
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    exact hw
  · intro h
    exact ⟨v.1, h, by simp [v.2]⟩

theorem restrict_nodup {l : List V} (h : l.Nodup) : (restrict f c l).Nodup := by
  classical
  refine h.filterMap ?_
  intro a b x ha hb
  simp only [Option.mem_def] at ha hb
  split_ifs at ha hb
  simp only [Option.some.injEq] at ha hb
  rw [← hb] at ha
  exact congrArg Subtype.val ha

theorem restrict_flatten (ps : List (List V)) :
    ((ps.map (restrict f c)).filter fun l => !l.isEmpty).flatten = restrict f c ps.flatten := by
  classical
  rw [List.flatten_filter_not_isEmpty]
  induction ps with
  | nil => simp [restrict]
  | cons l ps ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.flatten_cons]
    simp [restrict]

end

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {C : Type*} [Fintype C] [DecidableEq C] {f : V → C}

/-- The part of `G` over `c`. -/
abbrev part (G : SimpleGraph V) (f : V → C) (c : C) : SimpleGraph {v // f v = c} :=
  G.comap Subtype.val

theorem fibre_const (hf : ∀ u v, G.Adj u v → f u = f v) : ∀ (l : List V), l.IsChain G.Adj →
    ∀ u ∈ l, ∀ v ∈ l, f u = f v := by
  have key : ∀ (l : List V) (a : V), (a :: l).IsChain G.Adj → ∀ v ∈ l, f v = f a := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro a h v hv
      obtain ⟨hab, h'⟩ := List.isChain_cons_cons.mp h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (hf _ _ hab).symm
      · rw [ih b h' v hv]; exact (hf _ _ hab).symm
  intro l
  rcases l with _ | ⟨a, l⟩
  · simp
  · intro h
    have : ∀ u ∈ a :: l, f u = f a := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rfl
      · exact key l a h u hu
    intro u hu v hv
    rw [this u hu, this v hv]

theorem restrict_chain (c : C) : ∀ (l : List V), l.IsChain G.Adj → (∀ u ∈ l, f u = c) →
    (restrict f c l).IsChain (part G f c).Adj := by
  intro l h hc
  lift l to List {v // f v = c} using hc
  have : restrict f c (l.map Subtype.val) = l := by
    clear h
    induction l with
    | nil => simp [restrict]
    | cons a l ih =>
      rw [restrict, List.map_cons, List.filterMap_cons_some (b := a) (by simp [a.2])]
      exact congrArg _ ih
  rw [this]
  exact (List.isChain_map Subtype.val).mp h

theorem restrict_ne_nil (hf : ∀ u v, G.Adj u v → f u = f v) {c : C} {l : List V}
    (h : l.IsChain G.Adj) (hne : restrict f c l ≠ []) : ∀ u ∈ l, f u = c := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  intro u hu
  rw [fibre_const hf l h u hu v.1 ((mem_restrict f c).mp hv)]
  exact v.2

theorem isPathCover_restrict (hf : ∀ u v, G.Adj u v → f u = f v) {ps : List (List V)}
    (h : IsPathCover G ps) (c : C) :
    IsPathCover (part G f c) ((ps.map (restrict f c)).filter fun l => !l.isEmpty) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨hl, hne⟩ := List.mem_filter.mp hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    have hne : restrict f c m ≠ [] := by simpa using hne
    exact ⟨hne, restrict_chain c m (h.1 m hm).2 (restrict_ne_nil hf (h.1 m hm).2 hne)⟩
  · rw [restrict_flatten]
    exact restrict_nodup f c h.2.1
  · intro v
    rw [restrict_flatten]
    exact (mem_restrict f c).mpr (h.2.2 v.1)

theorem sum_length_le (hf : ∀ u v, G.Adj u v → f u = f v) : ∀ ps : List (List V),
    (∀ l ∈ ps, l ≠ [] ∧ l.IsChain G.Adj) →
    ∑ c, ((ps.map (restrict f c)).filter fun l => !l.isEmpty).length ≤ ps.length := by
  intro ps
  induction ps with
  | nil => simp
  | cons l ps ih =>
    intro h
    have h1 := ih fun m hm => h m (by simp [hm])
    obtain ⟨hne, hch⟩ := h l (by simp)
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hne
    have h2 : ∀ c, (((l :: ps).map (restrict f c)).filter fun l => !l.isEmpty).length
        ≤ (if f a = c then 1 else 0)
          + ((ps.map (restrict f c)).filter fun l => !l.isEmpty).length := by
      intro c
      rw [List.map_cons, List.filter_cons]
      by_cases hr : restrict f c l = []
      · simp [hr]
      · have hac : f a = c := restrict_ne_nil hf hch hr a ha
        split_ifs <;> simp <;> omega
    refine (Finset.sum_le_sum fun c _ => h2 c).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, List.length_cons]
    omega

theorem sum_pathCoverNum_le (hf : ∀ u v, G.Adj u v → f u = f v) :
    ∑ c, pathCoverNum (part G f c) ≤ pathCoverNum G := by
  obtain ⟨ps, h, hl⟩ := pathCoverNum_attained G
  rw [← hl]
  exact (Finset.sum_le_sum fun c _ => pathCoverNum_le (isPathCover_restrict hf h c)).trans
    (sum_length_le hf ps h.1)

theorem pathCoverNum_le_sum : pathCoverNum G ≤ ∑ c, pathCoverNum (part G f c) := by
  choose ps h hl using fun c => pathCoverNum_attained (part G f c)
  have hfl : ∀ c, ((ps c).map (List.map Subtype.val)).flatten = (ps c).flatten.map Subtype.val :=
    fun c => by rw [List.map_flatten]
  have hflat : ∀ L : List C, (L.flatMap fun c => (ps c).map (List.map Subtype.val)).flatten
      = L.flatMap fun c => (ps c).flatten.map Subtype.val := by
    intro L
    induction L with
    | nil => simp
    | cons c L ih => rw [List.flatMap_cons, List.flatten_append, ih, hfl, List.flatMap_cons]
  have hcover : IsPathCover G
      ((Finset.univ : Finset C).toList.flatMap fun c => (ps c).map (List.map Subtype.val)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro l hm
      obtain ⟨c, -, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
      obtain ⟨h1, h2⟩ := (h c).1 m hm'
      exact ⟨fun h0 => h1 (List.map_eq_nil_iff.mp h0), (List.isChain_map Subtype.val).mpr h2⟩
    · rw [hflat, List.nodup_flatMap]
      refine ⟨fun c _ => (h c).2.1.map Subtype.val_injective, ?_⟩
      refine (Finset.nodup_toList _).imp ?_
      intro c d hcd
      rw [Function.onFun, List.disjoint_left]
      rintro v hv hw
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
      obtain ⟨y, -, hy⟩ := List.mem_map.mp hw
      exact hcd (by rw [← x.2, ← y.2, hy])
    · intro v
      rw [hflat, List.mem_flatMap]
      exact ⟨f v, by simp, List.mem_map.mpr ⟨⟨v, rfl⟩, (h (f v)).2.2 _, rfl⟩⟩
  refine (pathCoverNum_le hcover).trans (le_of_eq ?_)
  rw [List.length_flatMap]
  simp only [List.length_map, hl]
  exact Finset.sum_map_toList _ _

variable [DecidableRel G.Adj]

theorem part_degree (hf : ∀ u v, G.Adj u v → f u = f v) (c : C) (v : {v // f v = c}) :
    (part G f c).degree v = G.degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext w
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hw
    exact ⟨⟨w, (hf _ _ hw).symm.trans v.2⟩, hw, rfl⟩

theorem sum_totalDomNum_le (hf : ∀ u v, G.Adj u v → f u = f v) (hd : ∀ v, G.degree v = 3) :
    ∑ c, totalDomNum (part G f c) ≤ totalDomNum G := by
  obtain ⟨D, hD, hcard⟩ := totalDomNum_attained hd
  rw [← hcard]
  have h1 : ∀ c, totalDomNum (part G f c) ≤ (D.filter fun v => f v = c).card := by
    intro c
    rw [← Finset.card_subtype]
    refine Nat.sInf_le ⟨_, ?_, rfl⟩
    intro v
    obtain ⟨u, hu, hadj⟩ := hD v.1
    exact ⟨⟨u, (hf _ _ hadj).symm.trans v.2⟩, by simpa using hu, hadj⟩
  refine (Finset.sum_le_sum fun c _ => h1 c).trans (le_of_eq ?_)
  exact (Finset.card_eq_sum_card_fiberwise fun v _ => Finset.mem_coe.mpr (Finset.mem_univ (f v))).symm

theorem totalDomNum_le_sum (hf : ∀ u v, G.Adj u v → f u = f v) (hd : ∀ v, G.degree v = 3) :
    totalDomNum G ≤ ∑ c, totalDomNum (part G f c) := by
  choose D hD hcard using fun c => totalDomNum_attained (G := part G f c)
    fun v => (part_degree hf c v).trans (hd v.1)
  have hdom : IsTotalDominating G
      (Finset.univ.biUnion fun c => (D c).map (Function.Embedding.subtype _)) := by
    intro v
    obtain ⟨u, hu, hadj⟩ := hD (f v) ⟨v, rfl⟩
    exact ⟨u.1, Finset.mem_biUnion.mpr ⟨f v, by simp, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩, hadj⟩
  have hle : totalDomNum G ≤
      (Finset.univ.biUnion fun c => (D c).map (Function.Embedding.subtype _)).card :=
    Nat.sInf_le ⟨_, hdom, rfl⟩
  refine hle.trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
  simp [hcard]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem mk_adj (u v : V) (h : G.Adj u v) :
    G.connectedComponentMk u = G.connectedComponentMk v :=
  SimpleGraph.ConnectedComponent.sound h.reachable

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem part_connected (c : G.ConnectedComponent) :
    (part G G.connectedComponentMk c).Connected := c.connected_toSimpleGraph

/-- **`2 p ≤ γ_t` for every cubic graph.** -/
theorem two_mul_le_all (hd : ∀ v, G.degree v = 3) : 2 * pathCoverNum G ≤ totalDomNum G := by
  classical
  have h1 := pathCoverNum_le_sum (G := G) (f := G.connectedComponentMk)
  have h2 := sum_totalDomNum_le mk_adj hd
  have h3 : ∑ c, 2 * pathCoverNum (part G G.connectedComponentMk c)
      ≤ ∑ c, totalDomNum (part G G.connectedComponentMk c) :=
    Finset.sum_le_sum fun c _ => two_mul_le (part_connected c)
      fun v => (part_degree mk_adj c v).trans (hd v.1)
  rw [← Finset.mul_sum] at h3
  omega

/-- **For every cubic graph, `γ_t = 2p` if and only if every connected component is `K₄`, `K₃,₃`
or the prism.** -/
theorem eq_iff_components (hd : ∀ v, G.degree v = 3) :
    totalDomNum G = 2 * pathCoverNum G ↔ ∀ c : G.ConnectedComponent,
      Nonempty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 4))) ∨
        Nonempty (c.toSimpleGraph ≃g k33) ∨ Nonempty (c.toSimpleGraph ≃g prism) := by
  classical
  have hd' : ∀ (c : G.ConnectedComponent) v, (part G G.connectedComponentMk c).degree v = 3 :=
    fun c v => (part_degree mk_adj c v).trans (hd v.1)
  have p1 := pathCoverNum_le_sum (G := G) (f := G.connectedComponentMk)
  have p2 := sum_pathCoverNum_le (G := G) mk_adj
  have t1 := sum_totalDomNum_le mk_adj hd
  have t2 := totalDomNum_le_sum mk_adj hd
  have hle : ∀ c ∈ (Finset.univ : Finset G.ConnectedComponent),
      2 * pathCoverNum (part G G.connectedComponentMk c)
        ≤ totalDomNum (part G G.connectedComponentMk c) :=
    fun c _ => two_mul_le (part_connected c) (hd' c)
  have hiff := Finset.sum_eq_sum_iff_of_le hle
  rw [← Finset.mul_sum] at hiff
  have hpart : ∀ c : G.ConnectedComponent,
      totalDomNum (part G G.connectedComponentMk c)
        = 2 * pathCoverNum (part G G.connectedComponentMk c) ↔
      Nonempty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 4))) ∨
        Nonempty (c.toSimpleGraph ≃g k33) ∨ Nonempty (c.toSimpleGraph ≃g prism) :=
    fun c => eq_iff_iso (part_connected c) (hd' c)
  constructor
  · intro h c
    exact (hpart c).mp ((hiff.mp (by omega) c (Finset.mem_univ c)).symm)
  · intro h
    have := hiff.mpr fun c _ => ((hpart c).mpr (h c)).symm
    omega

end CubicEq

#print axioms CubicEq.two_mul_le_all
#print axioms CubicEq.eq_iff_components
