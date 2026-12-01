import CubicEq.Pieces
import CubicEq.Labels

/-! Weights, and the score of a non-Hamiltonian piece. -/

set_option linter.unusedSectionVars false

namespace CubicEq

open Lab

theorem last_append {α : Type*} (l : List α) (x : α) : x ∈ (l ++ [x]).getLast? := by simp

theorem eq_of_mem_last {α : Type*} {l : List α} {x y : α} (h : x ∈ (l ++ [y]).getLast?) :
    x = y := by simpa using h.symm

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- The weight of an edge leaving the piece `l` at a distinguished vertex. -/
noncomputable def wt (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) : ℕ :=
  if l.length = 1 then 17
  else if IsHam G l ∧ 4 ≤ l.length ∧ 3 ≤ outl G l then 6 else 12

/-- Data: an optimal cover of a cubic graph, with the piece of each vertex. -/
structure Ctx (G : SimpleGraph V) [DecidableRel G.Adj] (ps : List (List V)) (pc : V → List V) :
    Prop where
  opt : Opt G ps
  deg : ∀ v, G.degree v = 3
  pc_mem : ∀ v, pc v ∈ ps
  mem_pc : ∀ v, v ∈ pc v

variable {ps : List (List V)} {pc : V → List V}

theorem Ctx.pc_eq (c : Ctx G ps pc) {l : List V} (hl : l ∈ ps) {v : V} (hv : v ∈ l) : pc v = l :=
  piece_unique c.opt.cover (c.pc_mem v) hl (c.mem_pc v) hv

theorem Ctx.nodup (c : Ctx G ps pc) {l : List V} (hl : l ∈ ps) : l.Nodup :=
  piece_nodup c.opt.cover hl

theorem Ctx.chain (c : Ctx G ps pc) {l : List V} (hl : l ∈ ps) : l.IsChain G.Adj :=
  (c.opt.cover.1 l hl).2

theorem Ctx.v1_end (c : Ctx G ps pc) {x : V} (h : IsV1 G (pc x) x) : IsEnd G (pc x) x :=
  isV1_isEnd (c.chain (c.pc_mem x)) h

open Classical in
/-- The weight carried by the pair `(v, s)`. -/
noncomputable def F (G : SimpleGraph V) [DecidableRel G.Adj] (pc : V → List V) (v s : V) : ℕ :=
  if IsV1 G (pc v) v ∧ G.Adj v s ∧ s ∉ pc v then wt G (pc v) else 0

noncomputable def outw (G : SimpleGraph V) [DecidableRel G.Adj] (pc : V → List V) (v : V) : ℕ :=
  ∑ s, F G pc v s

noncomputable def inn (G : SimpleGraph V) [DecidableRel G.Adj] (pc : V → List V) (s : V) : ℕ :=
  ∑ v, F G pc v s

theorem outw_v1 {v : V} (h : IsV1 G (pc v) v) : outw G pc v = wt G (pc v) * out G (pc v) v := by
  classical
  rw [outw, out]
  have : ∀ s, F G pc v s = if s ∈ G.neighborFinset v \ (pc v).toFinset then wt G (pc v) else 0 := by
    intro s
    simp [F, h]
  simp only [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]

theorem not_mem_symm (c : Ctx G ps pc) {v s : V} (h : s ∉ pc v) : v ∉ pc s := by
  intro hv
  have := c.pc_eq (c.pc_mem s) hv
  exact h (this ▸ c.mem_pc s)

theorem inn_end (c : Ctx G ps pc) {s : V} (h : IsEnd G (pc s) s) : inn G pc s = 0 := by
  classical
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [F, if_neg]
  rintro ⟨h1, h2, h3⟩
  refine ends_not_adj c.opt (c.pc_mem v) (c.pc_mem s) ?_ (c.v1_end h1) h h2
  intro he
  exact h3 (he ▸ c.mem_pc s)

/-- `x` is a distinguished vertex of another piece adjacent to `s`. -/
def ExtAt (G : SimpleGraph V) (pc : V → List V) (l : List V) (s x : V) : Prop :=
  IsV1 G (pc x) x ∧ G.Adj s x ∧ x ∉ l

theorem inn_eq (c : Ctx G ps pc) {l : List V} (hl : l ∈ ps) {s x : V} (hs : s ∈ l)
    (ho : out G l s ≤ 1) (hx : ExtAt G pc l s x) : inn G pc s = wt G (pc x) := by
  classical
  have hpc := c.pc_eq hl hs
  rw [inn, Finset.sum_eq_single x]
  · rw [F, if_pos]
    exact ⟨hx.1, hx.2.1.symm, not_mem_symm c (by rw [hpc]; exact hx.2.2)⟩
  · intro y _ hy
    rw [F, if_neg]
    rintro ⟨h1, h2, h3⟩
    have hyl : y ∉ l := hpc ▸ not_mem_symm c h3
    exact hy (out_unique ho hyl hx.2.2 h2.symm hx.2.1)
  · intro h; exact absurd (Finset.mem_univ x) h

theorem inn_zero (c : Ctx G ps pc) {l : List V} (hl : l ∈ ps) {s : V} (hs : s ∈ l)
    (hx : ∀ x, ¬ ExtAt G pc l s x) : inn G pc s = 0 := by
  classical
  have hpc := c.pc_eq hl hs
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [F, if_neg]
  rintro ⟨h1, h2, h3⟩
  exact hx y ⟨h1, h2.symm, hpc ▸ not_mem_symm c h3⟩

section Path

variable {o o' : V} {mid : List V}

/-- An internal vertex has two distinct neighbours on its path. -/
theorem mid_nbrs (hch : (o :: (mid ++ [o'])).IsChain G.Adj) (hnd : (o :: (mid ++ [o'])).Nodup)
    {s : V} (hs : s ∈ mid) : ∃ p q, p ∈ o :: (mid ++ [o']) ∧ q ∈ o :: (mid ++ [o']) ∧ p ≠ q ∧
      G.Adj s p ∧ G.Adj s q ∧ (p = o → s ∈ mid.head?) ∧ (q = o' → s ∈ mid.getLast?) ∧
      p ≠ o' ∧ q ≠ o := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hs
  have e : o :: (a ++ s :: b ++ [o']) = (o :: a) ++ s :: (b ++ [o']) := by simp
  rw [e] at hch hnd ⊢
  have hp : (o :: a).getLast (by simp) ∈ o :: a := List.getLast_mem _
  have hq : (b ++ [o']).head (by simp) ∈ b ++ [o'] := List.head_mem _
  have hc2 : (s :: (b ++ [o'])).IsChain G.Adj := hch.right_of_append
  have a1 : G.Adj ((o :: a).getLast (by simp)) s :=
    hch.rel_getLast_head_of_append (by simp) (by simp)
  have a2 : G.Adj s ((b ++ [o']).head (by simp)) := by
    have : ([s] ++ (b ++ [o'])).IsChain G.Adj := hc2
    exact this.rel_getLast_head_of_append (by simp) (by simp)
  have hdis := (List.nodup_append.mp hnd).2.2
  have hnda := (List.nodup_append.mp hnd).1
  have hndb := (List.nodup_append.mp hnd).2.1
  refine ⟨_, _, List.mem_append_left _ hp, List.mem_append_right _ (List.mem_cons_of_mem _ hq),
    hdis _ hp _ (List.mem_cons_of_mem _ hq), a1.symm, a2, ?_, ?_,
    hdis _ hp _ (by simp), (hdis _ (by simp) _ (List.mem_cons_of_mem _ hq)).symm⟩
  · intro h
    cases a with
    | nil => simp
    | cons x a =>
      exfalso
      rw [List.getLast_cons (by simp)] at h
      have : o ∈ x :: a := h ▸ List.getLast_mem _
      exact (List.nodup_cons.mp hnda).1 this
  · intro h
    cases b with
    | nil => simp
    | cons x b =>
      exfalso
      simp only [List.cons_append, List.head_cons] at h
      subst h
      have := (List.nodup_cons.mp (List.nodup_cons.mp hndb).2).1
      exact this (by simp)

variable (G pc o o' mid) in
open Classical in
/-- The label of an internal vertex. -/
noncomputable def lab (s : V) : Lab :=
  if ∃ x, ExtAt G pc (o :: (mid ++ [o'])) s x then
    if ∃ x, ExtAt G pc (o :: (mid ++ [o'])) s x ∧ wt G (pc x) = 6 then R else E
  else if G.Adj o s ∧ s ∉ mid.head? then A
  else if G.Adj o' s ∧ s ∉ mid.getLast? then B
  else N

/-- Assumptions on one non-Hamiltonian path piece. -/
structure PathCtx (G : SimpleGraph V) [DecidableRel G.Adj] (ps : List (List V))
    (pc : V → List V) (o : V) (mid : List V) (o' : V) : Prop where
  ctx : Ctx G ps pc
  mem : o :: (mid ++ [o']) ∈ ps
  ham : ¬ IsHam G (o :: (mid ++ [o']))

variable (c : PathCtx G ps pc o mid o')
include c

theorem PathCtx.ch : (o :: (mid ++ [o'])).IsChain G.Adj := c.ctx.chain c.mem
theorem PathCtx.nd : (o :: (mid ++ [o'])).Nodup := c.ctx.nodup c.mem

theorem PathCtx.out_le {s : V} (hs : s ∈ mid) : out G (o :: (mid ++ [o'])) s ≤ 1 := by
  obtain ⟨p, q, hp, hq, hne, h1, h2, -⟩ := mid_nbrs c.ch c.nd hs
  exact out_le_of_two (c.ctx.deg s) hp hq hne h1 h2

theorem three_nbrs {l : List V} {s p q r : V} (hd : G.degree s = 3) (hp : p ∈ l) (hq : q ∈ l)
    (hr : r ∈ l) (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) (a1 : G.Adj s p) (a2 : G.Adj s q)
    (a3 : G.Adj s r) : out G l s = 0 := by
  have h := out_add (l := l) hd
  have : 3 ≤ (G.neighborFinset s ∩ l.toFinset).card := by
    rw [← Finset.card_eq_three.mpr ⟨p, q, r, h1, h2, h3, rfl⟩]
    refine Finset.card_le_card ?_
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [*]
  omega

theorem no_ext_of_out {l : List V} {s : V} (h : out G l s = 0) (x : V) : ¬ ExtAt G pc l s x := by
  intro hx
  have := one_le_out hx.2.2 hx.2.1
  omega

theorem PathCtx.own1_out {s : V} (hs : s ∈ mid) (h : G.Adj o s) (h' : s ∉ mid.head?) :
    out G (o :: (mid ++ [o'])) s = 0 := by
  obtain ⟨p, q, hp, hq, hne, h1, h2, h3, -, -, h6⟩ := mid_nbrs c.ch c.nd hs
  exact three_nbrs c (c.ctx.deg s) hp hq (r := o) (by simp) hne (fun e => h' (h3 e)) h6 h1 h2 h.symm

theorem PathCtx.own2_out {s : V} (hs : s ∈ mid) (h : G.Adj o' s) (h' : s ∉ mid.getLast?) :
    out G (o :: (mid ++ [o'])) s = 0 := by
  obtain ⟨p, q, hp, hq, hne, h1, h2, -, h4, h5, -⟩ := mid_nbrs c.ch c.nd hs
  exact three_nbrs c (c.ctx.deg s) hp hq (r := o') (by simp) hne h5 (fun e => h' (h4 e)) h1 h2
    h.symm

theorem PathCtx.oo' : o ≠ o' := by
  have := c.nd
  rw [List.nodup_cons] at this
  rintro rfl
  exact this.1 (by simp)

theorem PathCtx.not_both {s : V} (hs : s ∈ mid) (h : G.Adj o s) (h' : s ∉ mid.head?)
    (k : G.Adj o' s) (k' : s ∉ mid.getLast?) : False := by
  obtain ⟨p, q, hp, hq, hne, h1, h2, h3, h4, h5, h6⟩ := mid_nbrs c.ch c.nd hs
  have hcard : ({p, q, o, o'} : Finset V).card = 4 := by
    have e1 : p ≠ o := fun e => h' (h3 e)
    have e2 : q ≠ o' := fun e => k' (h4 e)
    rw [Finset.card_insert_of_notMem (by simp [hne, e1, h5]),
      Finset.card_insert_of_notMem (by simp [h6, e2]), Finset.card_pair c.oo']
  have := nbr_card_le (c.ctx.deg s) (S := {p, q, o, o'}) (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h.symm
    · exact k.symm)
  omega

theorem PathCtx.lab_A {s : V} (hs : s ∈ mid) :
    lab G pc o o' mid s = A ↔ G.Adj o s ∧ s ∉ mid.head? := by
  constructor
  · intro h
    by_contra hcon
    simp only [lab] at h
    split_ifs at h
  · rintro ⟨h1, h2⟩
    have := c.own1_out hs h1 h2
    rw [lab, if_neg, if_pos ⟨h1, h2⟩]
    rintro ⟨x, hx⟩
    exact no_ext_of_out c this x hx

theorem PathCtx.lab_B {s : V} (hs : s ∈ mid) :
    lab G pc o o' mid s = B ↔ G.Adj o' s ∧ s ∉ mid.getLast? := by
  constructor
  · intro h
    by_contra hcon
    simp only [lab] at h
    split_ifs at h
  · rintro ⟨h1, h2⟩
    have := c.own2_out hs h1 h2
    rw [lab, if_neg, if_neg, if_pos ⟨h1, h2⟩]
    · rintro ⟨k1, k2⟩
      exact c.not_both hs k1 k2 h1 h2
    · rintro ⟨x, hx⟩
      exact no_ext_of_out c this x hx

theorem PathCtx.no_ext_of_end {s : V} (h : IsEnd G (o :: (mid ++ [o'])) s) (x : V) :
    ¬ ExtAt G pc (o :: (mid ++ [o'])) s x := by
  intro hx
  refine ends_not_adj c.ctx.opt c.mem (c.ctx.pc_mem x) ?_ h (c.ctx.v1_end hx.1) hx.2.1
  intro he
  exact hx.2.2 (he ▸ c.ctx.mem_pc x)

/-- Rotation at the first end. -/
theorem PathCtx.rot1 {a b : List V} {s s' : V} (hm : mid = a ++ s :: s' :: b) (h : G.Adj o s') :
    IsEnd G (o :: (mid ++ [o'])) s ∧ ¬ G.Adj o' s := by
  have hch := c.ch
  have e : o :: (mid ++ [o']) = (o :: a ++ [s]) ++ (s' :: (b ++ [o'])) := by rw [hm]; simp
  rw [e] at hch
  have hj : ((o :: (a ++ [s])).reverse ++ s' :: (b ++ [o'])).IsChain G.Adj :=
    chain_join (by simpa using hch.left_of_append) hch.right_of_append h
  have e2 : (o :: (a ++ [s])).reverse ++ s' :: (b ++ [o'])
      = s :: (a.reverse ++ o :: s' :: (b ++ [o'])) := by simp
  have hperm : (s :: (a.reverse ++ o :: s' :: (b ++ [o']))).Perm (o :: (mid ++ [o'])) := by
    rw [← e2, e]
    exact (List.reverse_perm _).append_right _
  rw [e2] at hj
  refine ⟨⟨_, hperm, hj⟩, fun hadj => c.ham ⟨?_, s, _, o', hperm, hj, ?_, hadj⟩⟩
  · rw [hm]; simp; omega
  · have : s :: (a.reverse ++ o :: s' :: (b ++ [o']))
        = (s :: (a.reverse ++ o :: s' :: b)) ++ [o'] := by simp
    rw [this]; exact last_append _ _

/-- Rotation at the last end. -/
theorem PathCtx.rot2 {a b : List V} {s s' : V} (hm : mid = a ++ s :: s' :: b) (h : G.Adj o' s) :
    IsEnd G (o :: (mid ++ [o'])) s' ∧ ¬ G.Adj o s' := by
  have hch := c.ch
  have e : o :: (mid ++ [o']) = (o :: a ++ [s]) ++ (s' :: (b ++ [o'])) := by rw [hm]; simp
  rw [e] at hch
  have hj : ((s' :: (b ++ [o'])) ++ (o :: a ++ [s]).reverse).IsChain G.Adj := by
    refine hch.right_of_append.append (chain_rev hch.left_of_append) ?_
    intro x hx y hy
    have hx' : x = o' := by
      have : s' :: (b ++ [o']) = (s' :: b) ++ [o'] := by simp
      rw [this] at hx; exact eq_of_mem_last hx
    have hy' : y = s := by simpa using hy.symm
    subst hx'; subst hy'
    exact h
  have e2 : (s' :: (b ++ [o'])) ++ (o :: a ++ [s]).reverse
      = s' :: ((b ++ [o']) ++ (s :: (a.reverse ++ [o]))) := by simp
  have hperm : (s' :: ((b ++ [o']) ++ (s :: (a.reverse ++ [o])))).Perm (o :: (mid ++ [o'])) := by
    rw [← e2, e]
    exact List.perm_append_comm.trans ((List.reverse_perm _).append_right _)
  rw [e2] at hj
  refine ⟨⟨_, hperm, hj⟩, fun hadj => c.ham ⟨?_, s', _, o, hperm, hj, ?_, hadj⟩⟩
  · rw [hm]; simp; omega
  · have : s' :: ((b ++ [o']) ++ (s :: (a.reverse ++ [o])))
        = (s' :: ((b ++ [o']) ++ (s :: a.reverse))) ++ [o] := by simp
    rw [this]; exact last_append _ _

theorem PathCtx.rule : (mid.map (lab G pc o o' mid)).IsChain Rule := by
  rw [List.isChain_map, List.isChain_iff_forall_rel_of_append_cons_cons]
  intro s s' a b hm
  have hs : s ∈ mid := by rw [hm]; simp
  have hs' : s' ∈ mid := by rw [hm]; simp
  constructor
  · intro hA
    obtain ⟨h1, -⟩ := (c.lab_A hs').mp hA
    obtain ⟨hend, hno⟩ := c.rot1 hm h1
    have hB : lab G pc o o' mid s ≠ B := fun h => hno ((c.lab_B hs).mp h).1
    have hne : ¬ ∃ x, ExtAt G pc (o :: (mid ++ [o'])) s x :=
      fun ⟨x, hx⟩ => c.no_ext_of_end hend x hx
    simp only [lab, if_neg hne] at hB ⊢
    split_ifs at hB ⊢ <;> simp at *
  · intro hB
    obtain ⟨h1, -⟩ := (c.lab_B hs).mp hB
    obtain ⟨hend, hno⟩ := c.rot2 hm h1
    have hA : lab G pc o o' mid s' ≠ A := fun h => hno ((c.lab_A hs').mp h).1
    have hne : ¬ ∃ x, ExtAt G pc (o :: (mid ++ [o'])) s' x :=
      fun ⟨x, hx⟩ => c.no_ext_of_end hend x hx
    simp only [lab, if_neg hne] at hA ⊢
    split_ifs at hA ⊢ <;> simp at *

theorem PathCtx.head_ne : A ∉ (mid.map (lab G pc o o' mid)).head? := by
  cases hm : mid with
  | nil => simp
  | cons s t =>
    intro h
    simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at h
    rw [← hm] at h
    have := (c.lab_A (s := s) (by rw [hm]; simp)).mp h
    exact this.2 (by rw [hm]; simp)

theorem PathCtx.last_ne : B ∉ (mid.map (lab G pc o o' mid)).getLast? := by
  intro h
  rw [List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, hB⟩ := h
  have := (c.lab_B (List.mem_of_mem_getLast? hs)).mp hB
  exact this.2 hs

theorem PathCtx.length_ge (h : mid ≠ []) : 3 ≤ (o :: (mid ++ [o'])).length := by
  have := List.length_pos_iff.mpr h
  simp; omega

theorem PathCtx.not_adj_ends (h : mid ≠ []) : ¬ G.Adj o' o := fun hadj =>
  c.ham ⟨c.length_ge h, o, _, o', List.Perm.refl _, c.ch, by
    rw [show o :: (mid ++ [o']) = (o :: mid) ++ [o'] by simp]; exact last_append _ _, hadj⟩

theorem mid_nodup : mid.Nodup := by
  have := c.nd
  rw [List.nodup_cons, List.nodup_append] at this
  exact this.2.1

theorem PathCtx.out_first : 2 ≤ out G (o :: (mid ++ [o'])) o
    + (mid.map (lab G pc o o' mid)).count A := by
  classical
  have h := out_add (l := o :: (mid ++ [o'])) (c.ctx.deg o)
  let S := (mid.filter fun s => lab G pc o o' mid s = A).toFinset
  have hS : S.card ≤ (mid.map (lab G pc o o' mid)).count A := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.count, List.countP_map, List.countP_eq_length_filter]
    refine le_of_eq (congrArg List.length (List.filter_congr fun x _ => ?_))
    simp [beq_eq_decide]
  have hsub : G.neighborFinset o ∩ (o :: (mid ++ [o'])).toFinset
      ⊆ insert ((mid ++ [o']).head (by simp)) S := by
    intro w hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    obtain ⟨hadj, rfl | hw | rfl⟩ := hw
    · exact absurd hadj (G.loopless.irrefl _)
    · by_cases hh : w ∈ mid.head?
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        cases hm : mid with
        | nil => rw [hm] at hw; simp at hw
        | cons x t => rw [hm] at hh; simpa using hh.symm
      · refine Finset.mem_insert_of_mem ?_
        simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hw, (c.lab_A hw).mpr ⟨hadj, hh⟩⟩
    · by_cases hm : mid = []
      · subst hm; simp
      · exact absurd hadj.symm (c.not_adj_ends hm)
  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

theorem PathCtx.out_last : 2 ≤ out G (o :: (mid ++ [o'])) o'
    + (mid.map (lab G pc o o' mid)).count B := by
  classical
  have h := out_add (l := o :: (mid ++ [o'])) (c.ctx.deg o')
  let S := (mid.filter fun s => lab G pc o o' mid s = B).toFinset
  have hS : S.card ≤ (mid.map (lab G pc o o' mid)).count B := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.count, List.countP_map, List.countP_eq_length_filter]
    refine le_of_eq (congrArg List.length (List.filter_congr fun x _ => ?_))
    simp [beq_eq_decide]
  have hsub : G.neighborFinset o' ∩ (o :: (mid ++ [o'])).toFinset
      ⊆ insert ((o :: mid).getLast (by simp)) S := by
    intro w hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    obtain ⟨hadj, rfl | hw | rfl⟩ := hw
    · by_cases hm : mid = []
      · subst hm; simp
      · exact absurd hadj (c.not_adj_ends hm)
    · by_cases hh : w ∈ mid.getLast?
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        have hne : mid ≠ [] := by rintro rfl; simp at hw
        rw [List.getLast_cons hne]
        rw [Option.mem_def, List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at hh
        exact hh.symm
      · refine Finset.mem_insert_of_mem ?_
        simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hw, (c.lab_B hw).mpr ⟨hadj, hh⟩⟩
    · exact absurd hadj (G.loopless.irrefl _)
  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

theorem PathCtx.count_A_le : (mid.map (lab G pc o o' mid)).count A ≤ 2 := by
  classical
  cases hm : mid with
  | nil => simp
  | cons x t =>
    rw [← hm]
    let S := (mid.filter fun s => lab G pc o o' mid s = A).toFinset
    have hS : S.card = (mid.map (lab G pc o o' mid)).count A := by
      rw [List.toFinset_card_of_nodup ((mid_nodup c).filter _), List.count, List.countP_map,
        List.countP_eq_length_filter]
      exact congrArg List.length (List.filter_congr fun x _ => by simp [beq_eq_decide])
    have hxo : G.Adj o x := by
      have := c.ch
      rw [hm, List.cons_append, List.isChain_cons_cons] at this
      exact this.1
    have hxS : x ∉ S := by
      intro hx
      simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
      exact ((c.lab_A hx.1).mp hx.2).2 (by rw [hm]; simp)
    have := nbr_card_le (c.ctx.deg o) (S := insert x S) (by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hxo
      · simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw
        exact ((c.lab_A hw.1).mp hw.2).1)
    rw [Finset.card_insert_of_notMem hxS] at this
    omega

theorem PathCtx.count_B_le : (mid.map (lab G pc o o' mid)).count B ≤ 2 := by
  classical
  by_cases hm : mid = []
  · simp [hm]
  · let S := (mid.filter fun s => lab G pc o o' mid s = B).toFinset
    have hS : S.card = (mid.map (lab G pc o o' mid)).count B := by
      rw [List.toFinset_card_of_nodup ((mid_nodup c).filter _), List.count, List.countP_map,
        List.countP_eq_length_filter]
      exact congrArg List.length (List.filter_congr fun x _ => by simp [beq_eq_decide])
    have hxo : G.Adj (mid.getLast hm) o' := by
      have h := c.ch
      rw [show o :: (mid ++ [o']) = [o] ++ (mid ++ [o']) by simp] at h
      have := h.right_of_append.rel_getLast_head_of_append hm (by simp)
      simpa using this
    have hxS : mid.getLast hm ∉ S := by
      intro hx
      simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
      exact ((c.lab_B hx.1).mp hx.2).2 (by rw [List.getLast?_eq_getLast_of_ne_nil hm]; simp)
    have := nbr_card_le (c.ctx.deg o') (S := insert (mid.getLast hm) S) (by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hxo.symm
      · simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw
        exact ((c.lab_B hw.1).mp hw.2).1)
    rw [Finset.card_insert_of_notMem hxS] at this
    omega

end Path

end CubicEq
