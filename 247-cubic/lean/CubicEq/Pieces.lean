import CubicEq.Basic

/-! Hamiltonian pieces, the distinguished vertices, and degree facts. -/

set_option linter.unusedSectionVars false

namespace CubicEq

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertices of the piece `l` carry a Hamiltonian cycle (at least three vertices). -/
def IsHam (G : SimpleGraph V) (l : List V) : Prop :=
  3 ≤ l.length ∧ ∃ x t y, (x :: t).Perm l ∧ (x :: t).IsChain G.Adj ∧ y ∈ (x :: t).getLast? ∧
    G.Adj y x

/-- Rotate a Hamiltonian cycle so that it starts at a given vertex. -/
theorem ham_rot {l : List V} (h : IsHam G l) {v : V} (hv : v ∈ l) :
    ∃ s q, (v :: s).Perm l ∧ (v :: s).IsChain G.Adj ∧ q ∈ s.getLast? ∧ G.Adj q v := by
  obtain ⟨hlen, x, t, y, hp, hc, hy, hyx⟩ := h
  have hv' : v ∈ x :: t := hp.mem_iff.mpr hv
  obtain ⟨a, b, hab⟩ := List.append_of_mem hv'
  have hlen' : (x :: t).length = l.length := hp.length_eq
  cases a with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    refine ⟨t, y, hp, hc, ?_, hyx⟩
    cases t with
    | nil => simp at hlen'; omega
    | cons z t => simpa [List.getLast?_cons_cons] using hy
  | cons x' a =>
    simp only [List.cons_append, List.cons.injEq] at hab
    obtain ⟨rfl, hab⟩ := hab
    have hc' := hc
    rw [hab] at hc hy
    have hc1 : (x :: a ++ [v]).IsChain G.Adj := by
      have : x :: (a ++ v :: b) = (x :: a ++ [v]) ++ b := by simp
      rw [this] at hc; exact hc.left_of_append
    have hc2 : (v :: b).IsChain G.Adj := by
      have : x :: (a ++ v :: b) = (x :: a) ++ (v :: b) := by simp
      rw [this] at hc; exact hc.right_of_append
    have hy2 : y ∈ (v :: b).getLast? := by
      have : x :: (a ++ v :: b) = (x :: a) ++ (v :: b) := by simp
      rw [this, List.getLast?_append_of_ne_nil _ (by simp)] at hy
      exact hy
    refine ⟨b ++ x :: a, (x :: a).getLast (by simp), ?_, ?_, ?_, ?_⟩
    · refine List.Perm.trans ?_ hp
      rw [hab]
      have : x :: (a ++ v :: b) = (x :: a) ++ (v :: b) := by simp
      rw [this, show v :: (b ++ x :: a) = (v :: b) ++ (x :: a) by simp]
      exact List.perm_append_comm
    · rw [show v :: (b ++ x :: a) = (v :: b) ++ (x :: a) by simp]
      refine hc2.append hc1.left_of_append ?_
      intro p hp' q hq
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
      rw [Option.mem_def] at hp' hy2
      rw [hy2, Option.some.injEq] at hp'
      subst hp'; subst hq
      exact hyx
    · rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_eq_getLast_of_ne_nil (by simp)]
      rfl
    · exact hc1.rel_getLast_head_of_append (by simp) (by simp)

theorem ham_isEnd {l : List V} (h : IsHam G l) {v : V} (hv : v ∈ l) : IsEnd G l v := by
  obtain ⟨s, q, hp, hc, -, -⟩ := ham_rot h hv
  exact ⟨s, hp, hc⟩

/-- The number of neighbours of `v` outside the piece `l`. -/
def out (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) (v : V) : ℕ :=
  (G.neighborFinset v \ l.toFinset).card

theorem out_add {l : List V} {v : V} (hd : G.degree v = 3) :
    out G l v + (G.neighborFinset v ∩ l.toFinset).card = 3 := by
  rw [out, Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree, hd]

/-- If `S` consists of neighbours of `v`, then `|S| ≤ 3`. -/
theorem nbr_card_le {v : V} (hd : G.degree v = 3) {S : Finset V} (hS : ∀ w ∈ S, G.Adj v w) :
    S.card ≤ 3 := by
  rw [← hd, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw => by simpa using hS w hw

theorem out_le_of_two {l : List V} {v p q : V} (hd : G.degree v = 3) (hp : p ∈ l) (hq : q ∈ l)
    (hne : p ≠ q) (h1 : G.Adj v p) (h2 : G.Adj v q) : out G l v ≤ 1 := by
  have h := out_add (l := l) hd
  have : 2 ≤ (G.neighborFinset v ∩ l.toFinset).card := by
    rw [← Finset.card_pair hne]
    refine Finset.card_le_card ?_
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [*]
  omega

/-- Two outside neighbours of a vertex with at most one outside neighbour coincide. -/
theorem out_unique {l : List V} {v x y : V} (h : out G l v ≤ 1) (hx : x ∉ l) (hy : y ∉ l)
    (h1 : G.Adj v x) (h2 : G.Adj v y) : x = y := by
  by_contra hne
  have : 2 ≤ out G l v := by
    rw [out, ← Finset.card_pair hne]
    refine Finset.card_le_card ?_
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [*]
  omega

theorem one_le_out {l : List V} {v x : V} (hx : x ∉ l) (h1 : G.Adj v x) : 1 ≤ out G l v := by
  rw [out, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  exact ⟨x, by simp [hx, h1]⟩

theorem ham_out_le {l : List V} (h : IsHam G l) (hnd : l.Nodup) {v : V} (hv : v ∈ l)
    (hd : G.degree v = 3) : out G l v ≤ 1 := by
  obtain ⟨s, q, hp, hc, hq, hqv⟩ := ham_rot h hv
  have hlen := hp.length_eq
  have hl3 := h.1
  match s, hp, hc, hq, hlen with
  | [], _, _, hq, _ => simp at hq
  | [p], _, _, _, hlen => simp at hlen; omega
  | p :: p' :: s, hp, hc, hq, _ =>
    have hnd' : (v :: p :: p' :: s).Nodup := hp.nodup_iff.mpr hnd
    have hq' : q ∈ p' :: s := by
      rw [List.getLast?_cons_cons] at hq
      exact List.mem_of_mem_getLast? hq
    rw [List.isChain_cons_cons] at hc
    refine out_le_of_two hd (hp.mem_iff.mp (by simp)) (hp.mem_iff.mp ?_) ?_ hc.1 hqv.symm
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq')
    · rintro rfl
      simp only [List.nodup_cons] at hnd'
      exact hnd'.2.1 hq'

/-- The distinguished vertices: all vertices of Hamiltonian pieces, the ends of the others. -/
def IsV1 (G : SimpleGraph V) (l : List V) (v : V) : Prop :=
  v ∈ l ∧ (IsHam G l ∨ v ∈ l.head? ∨ v ∈ l.getLast?)

theorem isV1_isEnd {l : List V} (hc : l.IsChain G.Adj) {v : V} (h : IsV1 G l v) :
    IsEnd G l v := by
  obtain ⟨hv, h | h | h⟩ := h
  · exact ham_isEnd h hv
  · cases l with
    | nil => simp at h
    | cons x t =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h
      subst h
      exact ⟨t, List.Perm.refl _, hc⟩
  · obtain ⟨a, rfl⟩ : ∃ a, l = a ++ [v] := by
      rw [Option.mem_def, List.getLast?_eq_some_iff] at h
      exact h
    refine ⟨a.reverse, ?_, ?_⟩
    · have := List.reverse_perm (a ++ [v])
      simpa using this
    · have := chain_rev hc
      simpa using this

theorem crossing (hc : G.Connected) {l : List V} {u w : V} (hu : u ∈ l) (hw : w ∉ l) :
    ∃ x y, x ∈ l ∧ y ∉ l ∧ G.Adj x y := by
  obtain ⟨p⟩ := hc.preconnected u w
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {z | z ∈ l} hu hw
  exact ⟨d.fst, d.snd, h1, h2, d.adj⟩

/-- Total number of edges leaving the piece `l`. -/
def outl (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) : ℕ := (l.map (out G l)).sum

theorem outl_eq {l : List V} (hnd : l.Nodup) : outl G l = ∑ v ∈ l.toFinset, out G l v :=
  (List.sum_toFinset _ hnd).symm

theorem outl_perm {l m : List V} (h : m.Perm l) : outl G m = outl G l := by
  have : out G m = out G l := by
    funext v
    rw [out, out, List.toFinset_eq_of_perm _ _ h]
  rw [outl, outl, this]
  exact (h.map _).sum_eq

theorem card_le_outl {l : List V} (hnd : l.Nodup) {S : Finset V}
    (hS : ∀ v ∈ S, v ∈ l ∧ 1 ≤ out G l v) : S.card ≤ outl G l := by
  rw [outl_eq hnd, Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun v hv => (hS v hv).2).trans ?_
  exact Finset.sum_le_sum_of_subset fun v hv => by simpa using (hS v hv).1

/-- A Hamiltonian piece with three vertices sends out three edges. -/
theorem outl_three {l : List V} (hnd : l.Nodup) (h3 : l.length = 3)
    (hd : ∀ v, G.degree v = 3) : 3 ≤ outl G l := by
  rw [← h3, ← List.toFinset_card_of_nodup hnd]
  refine card_le_outl hnd fun v hv => ⟨by simpa using hv, ?_⟩
  have h := out_add (l := l) (hd v)
  have : (G.neighborFinset v ∩ l.toFinset).card ≤ 2 := by
    have hsub : G.neighborFinset v ∩ l.toFinset ⊆ l.toFinset.erase v := by
      intro w hw
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.1.ne', hw.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv, List.toFinset_card_of_nodup hnd, h3] at this
    exact this
  omega

/-- A Hamiltonian piece with four vertices sends out an even number of edges. -/
theorem outl_four {l : List V} (hham : IsHam G l) (hnd : l.Nodup) (h4 : l.length = 4)
    (hd : ∀ v, G.degree v = 3) : Even (outl G l) := by
  obtain ⟨-, x, t, y, hp, hc, hy, hyx⟩ := hham
  rw [← outl_perm hp]
  have hlen := hp.length_eq
  have hnd' : (x :: t).Nodup := hp.nodup_iff.mpr hnd
  rw [h4] at hlen
  match t, hlen, hc, hy, hnd' with
  | [b, c, d], _, hc, hy, hnd' =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
    obtain ⟨hxb, hbc, hcd⟩ := hc
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hy
    subst hy
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd'
    obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hnd'
    have key : ∀ u p q r : V, p ≠ q → p ≠ r → q ≠ r → u ≠ p → u ≠ q → u ≠ r →
        G.Adj u p → G.Adj u q → ({u, p, q, r} : Finset V) = [x, b, c, d].toFinset →
        out G [x, b, c, d] u = if G.Adj u r then 0 else 1 := by
      intro u p q r h1 h2 h3 h4 h5 h6 a1 a2 hset
      have h := out_add (l := [x, b, c, d]) (hd u)
      rw [← hset] at h
      by_cases hr : G.Adj u r
      · have : G.neighborFinset u ∩ {u, p, q, r} = {p, q, r} := by
          ext w
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hw, rfl | hw'⟩
            · exact absurd hw (G.loopless.irrefl _)
            · exact hw'
          · rintro (rfl | rfl | rfl) <;> simp [*]
        rw [this, Finset.card_eq_three.mpr ⟨p, q, r, h1, h2, h3, rfl⟩] at h
        rw [if_pos hr]; omega
      · have : G.neighborFinset u ∩ {u, p, q, r} = {p, q} := by
          ext w
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hw, rfl | rfl | rfl | rfl⟩
            · exact absurd hw (G.loopless.irrefl _)
            · simp
            · simp
            · exact absurd hw hr
          · rintro (rfl | rfl) <;> simp [*]
        rw [this, Finset.card_pair h1] at h
        rw [if_neg hr]; omega
    have e1 := key x b d c (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      hxb hyx.symm (by ext w; simp; tauto)
    have e2 := key b x c d (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      hxb.symm hbc (by ext w; simp; tauto)
    have e3 := key c b d x (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      hbc.symm hcd (by ext w; simp; tauto)
    have e4 := key d c x b (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
      hcd.symm hyx (by ext w; simp; tauto)
    have s1 : G.Adj c x ↔ G.Adj x c := G.adj_comm _ _
    have s2 : G.Adj d b ↔ G.Adj b d := G.adj_comm _ _
    simp only [outl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2, e3, e4, s1,
      s2]
    by_cases g1 : G.Adj x c <;> by_cases g2 : G.Adj b d <;> simp [g1, g2] <;> decide

end CubicEq
