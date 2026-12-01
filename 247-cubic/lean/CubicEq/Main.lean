import CubicEq.Score

/-!
# Total domination and path covers in connected cubic graphs

For a connected cubic graph `G`: if `p(G) ≥ 2` then `6 p(G) < n`; hence `2 p(G) ≤ γ_t(G)`, with
equality if and only if `n ≤ 6`. (The connected cubic graphs with at most six vertices are `K₄`,
`K₃,₃` and the prism `K₃ □ K₂`.)
-/

set_option linter.unusedSectionVars false

namespace CubicEq

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem sum_pieces {ps : List (List V)} (h : IsPathCover G ps) (f : V → ℕ) :
    (ps.map fun l => (l.map f).sum).sum = ∑ v, f v := by
  have h1 : ∀ qs : List (List V),
      (qs.map fun l => (l.map f).sum).sum = (qs.flatten.map f).sum := by
    intro qs
    induction qs with
    | nil => simp
    | cons l qs ih => simp [ih]
  rw [h1, ← List.sum_toFinset f h.2.1]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v
  have := h.2.2 v
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
  exact this

theorem list_sum_lt {α : Type*} (f g : α → ℕ) : ∀ L : List α, (∀ x ∈ L, 60 + f x < g x) →
    61 * L.length + (L.map f).sum ≤ (L.map g).sum := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons x L ih =>
    intro h
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- **If a connected cubic graph has no Hamiltonian path, then `6 p < n`.** -/
theorem six_mul_lt (hc : G.Connected) (hd : ∀ v, G.degree v = 3) (hp : 2 ≤ pathCoverNum G) :
    6 * pathCoverNum G < Fintype.card V := by
  classical
  obtain ⟨ps, hopt⟩ := exists_opt G
  have hex : ∀ v, ∃ l, l ∈ ps ∧ v ∈ l := fun v => by
    obtain ⟨l, hl, hv⟩ := List.mem_flatten.mp (hopt.cover.2.2 v)
    exact ⟨l, hl, hv⟩
  choose pc h1 h2 using hex
  have c : Ctx G ps pc := ⟨hopt, hd, h1, h2⟩
  have hlen : 2 ≤ ps.length := by rw [hopt.len]; exact hp
  have key := list_sum_lt (fun l => (l.map (inn G pc)).sum)
    (fun l => 10 * l.length + (l.map (outw G pc)).sum) ps fun l hl => score c hc hlen hl
  have e1 := sum_pieces hopt.cover (inn G pc)
  have e2 := sum_pieces hopt.cover (outw G pc)
  have e3 := sum_pieces hopt.cover (fun _ => 10)
  have e4 : (ps.map fun l => 10 * l.length + (l.map (outw G pc)).sum).sum
      = (ps.map fun l => (l.map fun _ => 10).sum).sum
        + (ps.map fun l => (l.map (outw G pc)).sum).sum := by
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    simp [mul_comm]
  have e5 : ∑ s, inn G pc s = ∑ v, outw G pc v := by
    simp only [inn, outw]
    exact Finset.sum_comm
  rw [e4, e3, e2, e1, e5] at key
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at key
  rw [hopt.len] at key
  omega

/-- `D` is a total dominating set: every vertex has a neighbour in `D`. -/
def IsTotalDominating (G : SimpleGraph V) (D : Finset V) : Prop := ∀ v, ∃ u ∈ D, G.Adj v u

/-- The total domination number. -/
noncomputable def totalDomNum (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, IsTotalDominating G D ∧ D.card = k}

theorem exists_nbr (hd : ∀ v, G.degree v = 3) (v : V) : ∃ u, G.Adj v u := by
  have : 0 < G.degree v := by rw [hd]; norm_num
  rwa [G.degree_pos_iff_exists_adj] at this

theorem totalDomNum_attained (hd : ∀ v, G.degree v = 3) :
    ∃ D : Finset V, IsTotalDominating G D ∧ D.card = totalDomNum G := by
  have hne : {k | ∃ D : Finset V, IsTotalDominating G D ∧ D.card = k}.Nonempty :=
    ⟨_, Finset.univ, fun v => by
      obtain ⟨u, hu⟩ := exists_nbr hd v
      exact ⟨u, Finset.mem_univ _, hu⟩, rfl⟩
  exact Nat.sInf_mem hne

theorem card_le_three_mul (hd : ∀ v, G.degree v = 3) :
    Fintype.card V ≤ 3 * totalDomNum G := by
  obtain ⟨D, hD, hcard⟩ := totalDomNum_attained hd
  rw [← hcard, mul_comm, ← Finset.card_univ]
  have hsub : (Finset.univ : Finset V) ⊆ D.biUnion fun u => G.neighborFinset u := by
    intro v _
    obtain ⟨u, hu, hadj⟩ := hD v
    exact Finset.mem_biUnion.mpr ⟨u, hu, by simpa using hadj.symm⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun u _ => ?_)
  rw [SimpleGraph.card_neighborFinset_eq_degree, hd]

theorem two_le_totalDomNum [Nonempty V] (hd : ∀ v, G.degree v = 3) : 2 ≤ totalDomNum G := by
  obtain ⟨D, hD, hcard⟩ := totalDomNum_attained hd
  obtain ⟨u, hu, -⟩ := hD (Classical.arbitrary V)
  obtain ⟨w, hw, hadj⟩ := hD u
  rw [← hcard, ← Finset.card_pair hadj.ne]
  refine Finset.card_le_card ?_
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

theorem one_le_pathCoverNum [Nonempty V] (G : SimpleGraph V) : 1 ≤ pathCoverNum G := by
  obtain ⟨ps, ⟨-, -, hall⟩, hlen⟩ := pathCoverNum_attained G
  rw [← hlen]
  rcases ps with _ | ⟨l, ps⟩
  · simpa using hall (Classical.arbitrary V)
  · simp

/-- **`2 p(G) ≤ γ_t(G)` for connected cubic graphs** (DeLaViña, Liu, Pepper, Waller and West). -/
theorem two_mul_le (hc : G.Connected) (hd : ∀ v, G.degree v = 3) :
    2 * pathCoverNum G ≤ totalDomNum G := by
  have := hc.nonempty
  have h1 := two_le_totalDomNum hd
  have h2 := card_le_three_mul hd
  by_cases hp : 2 ≤ pathCoverNum G
  · have := six_mul_lt hc hd hp
    omega
  · omega

/-- The inequality is strict when there is no Hamiltonian path. -/
theorem two_mul_lt (hc : G.Connected) (hd : ∀ v, G.degree v = 3) (hp : 2 ≤ pathCoverNum G) :
    2 * pathCoverNum G < totalDomNum G := by
  have h2 := card_le_three_mul hd
  have := six_mul_lt hc hd hp
  omega

theorem eq_of_nbrs {v a b c w : V} (hd : G.degree v = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (hw : G.Adj v w) :
    w = a ∨ w = b ∨ w = c := by
  by_contra hcon
  push Not at hcon
  have hcard : ({w, a, b, c} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hcon.1, hcon.2.1, hcon.2.2]),
      Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩]
  have := nbr_card_le hd (S := {w, a, b, c}) (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  omega

/-- A connected cubic graph with at most six vertices has two adjacent vertices dominating it. -/
theorem exists_pair (hc : G.Connected) (hd : ∀ v, G.degree v = 3) (hn : Fintype.card V ≤ 6) :
    ∃ u v, G.Adj u v ∧ IsTotalDominating G {u, v} := by
  classical
  have hdom : ∀ u v, G.Adj u v → (∀ w, G.Adj u w ∨ G.Adj v w) → IsTotalDominating G {u, v} := by
    intro u v _ h w
    rcases h w with h | h
    · exact ⟨u, by simp, h.symm⟩
    · exact ⟨v, by simp, h.symm⟩
  by_cases htri : ∃ u v, G.Adj u v ∧ ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)
  · obtain ⟨u, v, huv, hno⟩ := htri
    refine ⟨u, v, huv, hdom u v huv fun w => ?_⟩
    have hdis : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hno w ⟨by simpa using h1, by simpa using h2⟩
    have hcard : (G.neighborFinset u ∪ G.neighborFinset v).card = 6 := by
      rw [Finset.card_union_of_disjoint hdis, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, hd, hd]
    have huniv : G.neighborFinset u ∪ G.neighborFinset v = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ]
      have := Finset.card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
      omega
    have : w ∈ G.neighborFinset u ∪ G.neighborFinset v := by rw [huniv]; simp
    simpa using this
  · push Not at htri
    obtain ⟨u⟩ := hc.nonempty
    -- `b` is adjacent to both other neighbours of `u`
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc', hba, hbc'⟩ : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        G.Adj u a ∧ G.Adj u b ∧ G.Adj u c ∧ G.Adj b a ∧ G.Adj b c := by
      have h3 : (G.neighborFinset u).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hd]
      obtain ⟨x, y, z, hxy, hxz, hyz, hN⟩ := Finset.card_eq_three.mp h3
      have hx : G.Adj u x := by
        have : x ∈ G.neighborFinset u := by rw [hN]; simp
        simpa using this
      have hy : G.Adj u y := by
        have : y ∈ G.neighborFinset u := by rw [hN]; simp
        simpa using this
      have hz : G.Adj u z := by
        have : z ∈ G.neighborFinset u := by rw [hN]; simp
        simpa using this
      have hmem : ∀ w, G.Adj u w → w = x ∨ w = y ∨ w = z := fun w hw => by
        have : w ∈ G.neighborFinset u := by simpa using hw
        rw [hN] at this
        simpa using this
      obtain ⟨p, hp1, hp2⟩ := htri u x hx
      obtain ⟨q, hq1, hq2⟩ := htri u y hy
      obtain ⟨r, hr1, hr2⟩ := htri u z hz
      rcases hmem p hp1 with rfl | rfl | rfl
      · exact absurd hp2 (G.loopless.irrefl _)
      · rcases hmem r hr1 with rfl | rfl | rfl
        · exact ⟨p, r, z, hxy.symm, hyz, hxz, hy, hx, hz, hp2, hr2.symm⟩
        · exact ⟨x, r, z, hxy, hxz, hyz, hx, hy, hz, hp2.symm, hr2.symm⟩
        · exact absurd hr2 (G.loopless.irrefl _)
      · rcases hmem q hq1 with rfl | rfl | rfl
        · exact ⟨y, q, p, hxy.symm, hyz, hxz, hy, hx, hz, hq2.symm, hp2⟩
        · exact absurd hq2 (G.loopless.irrefl _)
        · exact ⟨x, q, y, hxz, hxy, hyz.symm, hx, hz, hy, hp2.symm, hq2.symm⟩
    -- `a` and `c` are adjacent
    have hacadj : G.Adj a c := by
      by_contra hno
      obtain ⟨x, hx, hxu, hxb⟩ : ∃ x, G.Adj a x ∧ x ≠ u ∧ x ≠ b := by
        by_contra hcon
        push Not at hcon
        have hsub : G.neighborFinset a ⊆ {u, b} := by
          intro w hw
          have hw : G.Adj a w := by simpa using hw
          by_cases h : w = u
          · simp [h]
          · simp [hcon w hw h]
        have := (Finset.card_le_card hsub).trans Finset.card_le_two
        rw [SimpleGraph.card_neighborFinset_eq_degree, hd] at this
        omega
      have hxc : x ≠ c := fun h => hno (h ▸ hx)
      obtain ⟨y, hy1, hy2⟩ := htri a x hx
      have hub : u ≠ b := hb.ne
      rcases eq_of_nbrs (hd a) hub hxu.symm hxb.symm ha.symm hba.symm hx hy1 with rfl | rfl | rfl
      · rcases eq_of_nbrs (hd y) hab hac hbc ha hb hc' hy2.symm with h | h | h
        · exact hx.ne h.symm
        · exact hxb h
        · exact hxc h
      · rcases eq_of_nbrs (hd y) ha.ne hc'.ne hac hb.symm hba hbc' hy2.symm with h | h | h
        · exact hxu h
        · exact hx.ne h.symm
        · exact hxc h
      · exact G.loopless.irrefl _ hy2
    refine ⟨u, a, ha, hdom u a ha fun w => ?_⟩
    by_contra hcon
    push Not at hcon
    have hwl : w ∉ [u, a, b, c] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl; exact hcon.2 ha.symm
      · rintro rfl; exact hcon.1 ha
      · rintro rfl; exact hcon.1 hb
      · rintro rfl; exact hcon.1 hc'
    obtain ⟨x, y, hx, hy, hxy⟩ := crossing hc (l := [u, a, b, c]) (u := u) (by simp) hwl
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hy
    rcases hx with rfl | rfl | rfl | rfl
    · rcases eq_of_nbrs (hd x) hab hac hbc ha hb hc' hxy with h | h | h <;> tauto
    · rcases eq_of_nbrs (hd x) hb.ne hc'.ne hbc ha.symm hba.symm hacadj hxy with h | h | h <;> tauto
    · rcases eq_of_nbrs (hd x) ha.ne hc'.ne hac hb.symm hba hbc' hxy with h | h | h <;> tauto
    · rcases eq_of_nbrs (hd x) ha.ne hb.ne hab hc'.symm hacadj.symm hbc'.symm hxy with h | h | h <;>
        tauto

/-- **Equality holds exactly for the connected cubic graphs with at most six vertices.** -/
theorem eq_iff (hc : G.Connected) (hd : ∀ v, G.degree v = 3) :
    totalDomNum G = 2 * pathCoverNum G ↔ Fintype.card V ≤ 6 := by
  classical
  have := hc.nonempty
  have hp1 := one_le_pathCoverNum G
  have h2 := card_le_three_mul hd
  constructor
  · intro h
    by_cases hp : 2 ≤ pathCoverNum G
    · have := two_mul_lt hc hd hp
      omega
    · omega
  · intro hn
    have hp : pathCoverNum G = 1 := by
      by_contra hcon
      have := six_mul_lt hc hd (by omega)
      omega
    obtain ⟨u, v, huv, hD⟩ := exists_pair hc hd hn
    have hle : totalDomNum G ≤ ({u, v} : Finset V).card := Nat.sInf_le ⟨_, hD, rfl⟩
    rw [Finset.card_pair huv.ne] at hle
    have := two_le_totalDomNum hd
    omega

end CubicEq

#print axioms CubicEq.six_mul_lt
#print axioms CubicEq.two_mul_le
#print axioms CubicEq.eq_iff
