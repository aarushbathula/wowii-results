import CubicEq.Paths

/-! Every piece of an optimal cover has positive score. -/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace CubicEq

open Lab

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {ps : List (List V)} {pc : V → List V}

theorem wt_single {l : List V} (h : l.length = 1) : wt G l = 17 := by simp [wt, h]

theorem wt_le {l : List V} (h : l.length ≠ 1) : wt G l = 6 ∨ wt G l = 12 := by
  classical
  unfold wt
  rw [if_neg h]
  split_ifs <;> simp

theorem wt_not_ham {l : List V} (h : l.length ≠ 1) (hh : ¬ IsHam G l) : wt G l = 12 := by
  classical
  unfold wt
  rw [if_neg h, if_neg (fun h' => hh h'.1)]

theorem end_nbr {m : List V} (hch : m.IsChain G.Adj) (hlen : 2 ≤ m.length) {q : V}
    (hq : q ∈ m.head? ∨ q ∈ m.getLast?) : ∃ r ∈ m, G.Adj q r := by
  have key : ∀ m : List V, m.IsChain G.Adj → 2 ≤ m.length → q ∈ m.head? → ∃ r ∈ m, G.Adj q r := by
    intro m hch hlen hq
    match m, hlen with
    | x :: y :: t, _ =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
      subst hq
      rw [List.isChain_cons_cons] at hch
      exact ⟨y, by simp, hch.1⟩
  rcases hq with hq | hq
  · exact key m hch hlen hq
  · obtain ⟨r, hr, h⟩ := key m.reverse (chain_rev hch) (by simpa using hlen) (by simpa using hq)
    exact ⟨r, by simpa using hr, h⟩

/-- In a Hamiltonian piece with three vertices, any two vertices are joined by a Hamiltonian
path. -/
theorem triangle_path {m : List V} (hh : IsHam G m) (h3 : m.length = 3) {v w : V} (hv : v ∈ m)
    (hw : w ∈ m) (hne : v ≠ w) : ∃ t, (v :: t).Perm m ∧ (v :: t).IsChain G.Adj ∧
      w ∈ (v :: t).getLast? := by
  obtain ⟨s, q, hp, hc, hq, hqv⟩ := ham_rot hh hv
  have hlen := hp.length_eq
  rw [h3] at hlen
  match s, hlen, hp, hc, hq with
  | [a, b], _, hp, hc, hq =>
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hq
    subst hq
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
    have hw' := hp.mem_iff.mpr hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact absurd rfl hne
    · refine ⟨[b, w], (List.Perm.cons v (List.Perm.swap w b [])).trans hp, ?_, by simp⟩
      simp [hqv.symm, hc.2.symm]
    · exact ⟨[a, w], hp, by simp [hc.1, hc.2], by simp⟩

section Path

variable {o o' : V} {mid : List V} (c : PathCtx G ps pc o mid o')
include c

theorem PathCtx.lab_E {s : V} (h : lab G pc o o' mid s = E) :
    ∃ x, ExtAt G pc (o :: (mid ++ [o'])) s x ∧ wt G (pc x) ≠ 6 := by
  classical
  unfold lab at h
  by_cases h1 : ∃ x, ExtAt G pc (o :: (mid ++ [o'])) s x
  · obtain ⟨x, hx⟩ := h1
    refine ⟨x, hx, fun h6 => ?_⟩
    rw [if_pos ⟨x, hx⟩, if_pos ⟨x, hx, h6⟩] at h
    simp at h
  · rw [if_neg h1] at h
    split_ifs at h

theorem PathCtx.pc_ne {x : V} (hx : x ∉ o :: (mid ++ [o'])) : o :: (mid ++ [o']) ≠ pc x :=
  fun h => hx (h ▸ c.ctx.mem_pc x)

/-- Consecutive internal vertices attached to other pieces are attached to the same piece. -/
theorem PathCtx.same_piece {a b : List V} {s s' x x' : V} (hm : mid = a ++ s :: s' :: b)
    (h : ExtAt G pc (o :: (mid ++ [o'])) s x) (h' : ExtAt G pc (o :: (mid ++ [o'])) s' x') :
    pc x = pc x' := by
  by_contra hne
  have e : o :: (mid ++ [o']) = (o :: a) ++ s :: s' :: (b ++ [o']) := by rw [hm]; simp
  exact no_split c.ctx.opt c.mem (c.ctx.pc_mem x) (c.ctx.pc_mem x') (c.pc_ne h.2.2)
    (c.pc_ne h'.2.2) hne e (c.ctx.v1_end h.1) (c.ctx.v1_end h'.1) h.2.1 h'.2.1

theorem PathCtx.no_ins {a b : List V} {s s' x x' : V} (hm : mid = a ++ s :: s' :: b)
    (h : ExtAt G pc (o :: (mid ++ [o'])) s x) (h' : ExtAt G pc (o :: (mid ++ [o'])) s' x')
    {t : List V} (hp : (x :: t).Perm (pc x)) (hct : (x :: t).IsChain G.Adj)
    (hl : x' ∈ (x :: t).getLast?) : False := by
  have e : o :: (mid ++ [o']) = (o :: a) ++ s :: s' :: (b ++ [o']) := by rw [hm]; simp
  exact no_insert c.ctx.opt c.mem (c.ctx.pc_mem x) (c.pc_ne h.2.2) e hp hct hl h.2.1 h'.2.1

/-- Attached to the same non-Hamiltonian piece: attached to the same end. -/
theorem PathCtx.same_end {a b : List V} {s s' x x' : V} (hm : mid = a ++ s :: s' :: b)
    (h : ExtAt G pc (o :: (mid ++ [o'])) s x) (h' : ExtAt G pc (o :: (mid ++ [o'])) s' x')
    (hh : ¬ IsHam G (pc x)) : x = x' := by
  by_contra hne
  have hsame := c.same_piece hm h h'
  have hch := c.ctx.chain (c.ctx.pc_mem x)
  have h1 := h.1.2.resolve_left hh
  have h2 := h'.1.2
  rw [← hsame] at h2
  have h2 := h2.resolve_left hh
  have hdir : ∀ {y z : V} {m : List V}, m.IsChain G.Adj → y ∈ m.head? → z ∈ m.getLast? →
      ∃ t, (y :: t).Perm m ∧ (y :: t).IsChain G.Adj ∧ z ∈ (y :: t).getLast? := by
    intro y z m hc hy hz
    cases m with
    | nil => simp at hy
    | cons u t =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact ⟨t, List.Perm.refl _, hc, hz⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [Option.mem_def] at h1 h2
    rw [h1, Option.some.injEq] at h2
    exact hne h2
  · obtain ⟨t, hp, hc, hl⟩ := hdir hch h1 h2
    exact c.no_ins hm h h' hp hc hl
  · obtain ⟨t, hp, hc, hl⟩ := hdir (chain_rev hch) (y := x) (z := x') (by simpa using h1)
      (by simpa using h2)
    exact c.no_ins hm h h' (hp.trans (List.reverse_perm _)) hc hl
  · rw [Option.mem_def] at h1 h2
    rw [h1, Option.some.injEq] at h2
    exact hne h2

theorem PathCtx.noEEE : NoEEE (mid.map (lab G pc o o' mid)) := by
  rintro ⟨L₁, L₂, hL⟩
  obtain ⟨a', b, hmid, ha'', -⟩ := List.map_eq_append_iff.mp hL.symm
  obtain ⟨a, t, ha', -, ht⟩ := List.map_eq_append_iff.mp ha''
  have hlen3 : t.length = 3 := by simpa using congrArg List.length ht
  obtain ⟨s₁, s₂, s₃, rfl⟩ := List.length_eq_three.mp hlen3
  ·
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ht
    obtain ⟨e1, e2, e3⟩ := ht
    have hm : mid = a ++ s₁ :: s₂ :: s₃ :: b := by rw [hmid, ha']; simp
    have hm' : mid = (a ++ [s₁]) ++ s₂ :: s₃ :: b := by rw [hm]; simp
    obtain ⟨x₁, h₁, w₁⟩ := c.lab_E e1
    obtain ⟨x₂, h₂, w₂⟩ := c.lab_E e2
    obtain ⟨x₃, h₃, w₃⟩ := c.lab_E e3
    have p12 := c.same_piece hm h₁ h₂
    have p23 := c.same_piece hm' h₂ h₃
    have hnd := mid_nodup c
    rw [hm] at hnd
    have hnd3 : (s₁ :: s₂ :: s₃ :: b).Nodup := (List.nodup_append.mp hnd).2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd3
    obtain ⟨⟨n12, n13, -⟩, ⟨n23, -⟩, -⟩ := hnd3
    have hmem : ∀ s ∈ mid, s ∉ pc x₁ := by
      intro s hs hs'
      have h1 := c.ctx.pc_eq c.mem (v := s) (by simp [hs])
      have h2 := c.ctx.pc_eq (c.ctx.pc_mem x₁) hs'
      exact c.pc_ne h₁.2.2 (h1.symm.trans h2)
    have ms₁ := hmem s₁ (by rw [hm]; simp)
    have ms₂ := hmem s₂ (by rw [hm]; simp)
    have ms₃ := hmem s₃ (by rw [hm]; simp)
    have v1 := c.ctx.mem_pc x₁
    have v2 : x₂ ∈ pc x₁ := p12 ▸ c.ctx.mem_pc x₂
    have v3 : x₃ ∈ pc x₁ := (p12.trans p23) ▸ c.ctx.mem_pc x₃
    have hnds := c.ctx.nodup (c.ctx.pc_mem x₁)
    have hlen1 : (pc x₁).length ≠ 1 := by
      intro h
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h
      have hyx : pc x₁ = [x₁] := by
        rw [hy] at v1 ⊢
        simp at v1
        rw [v1]
      obtain ⟨p, q, hpq⟩ := single_adj c.ctx.opt (v := x₁) (y := s₁) (hyx ▸ c.ctx.pc_mem x₁) c.mem
        (hyx ▸ c.pc_ne h₁.2.2) (by rw [hm]; simp) h₁.2.1.symm
      have := congrArg List.length hpq
      rw [hm] at this
      simp at this
      omega
    by_cases hh : IsHam G (pc x₁)
    · have hne : ∀ {x x' s s' : V}, x ∈ pc x₁ → s ∉ pc x₁ → s' ∉ pc x₁ → s ≠ s' → G.Adj s x →
          G.Adj s' x' → x ≠ x' := by
        intro x x' s s' hx hs hs' hss a1 a2 hxx
        subst hxx
        exact hss (out_unique (ham_out_le hh hnds hx (c.ctx.deg x)) hs hs' a1.symm a2.symm)
      have d12 := hne v1 ms₁ ms₂ n12 h₁.2.1 h₂.2.1
      have d13 := hne v1 ms₁ ms₃ n13 h₁.2.1 h₃.2.1
      have d23 := hne v2 ms₂ ms₃ n23 h₂.2.1 h₃.2.1
      have h3 : 3 ≤ outl G (pc x₁) := by
        rw [← Finset.card_eq_three.mpr ⟨x₁, x₂, x₃, d12, d13, d23, rfl⟩]
        refine card_le_outl hnds fun x hx => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨v1, one_le_out ms₁ h₁.2.1.symm⟩
        · exact ⟨v2, one_le_out ms₂ h₂.2.1.symm⟩
        · exact ⟨v3, one_le_out ms₃ h₃.2.1.symm⟩
      have hl3 : (pc x₁).length = 3 := by
        have hge := hh.1
        by_contra hcon
        apply w₁
        classical
        unfold wt
        rw [if_neg hlen1, if_pos ⟨hh, by omega, h3⟩]
      obtain ⟨t, hp, hc, hl⟩ := triangle_path hh hl3 v1 v2 d12
      exact c.no_ins hm h₁ h₂ hp hc hl
    · have e12 := c.same_end hm h₁ h₂ hh
      have e23 := c.same_end hm' h₂ h₃ (p12 ▸ hh)
      subst e12; subst e23
      have hlen : 2 ≤ (pc x₁).length := by
        have := List.length_pos_iff.mpr (List.ne_nil_of_mem v1)
        omega
      obtain ⟨r, hr, har⟩ := end_nbr (c.ctx.chain (c.ctx.pc_mem x₁)) hlen (h₁.1.2.resolve_left hh)
      have hr1 : r ≠ s₁ := fun h => ms₁ (h ▸ hr)
      have hr2 : r ≠ s₂ := fun h => ms₂ (h ▸ hr)
      have hr3 : r ≠ s₃ := fun h => ms₃ (h ▸ hr)
      have hcard : ({r, s₁, s₂, s₃} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hr1, hr2, hr3]),
          Finset.card_eq_three.mpr ⟨s₁, s₂, s₃, n12, n13, n23, rfl⟩]
      have := nbr_card_le (c.ctx.deg x₁) (S := {r, s₁, s₂, s₃}) (by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact har
        · exact h₁.2.1.symm
        · exact h₂.2.1.symm
        · exact h₃.2.1.symm)
      omega

/-- The cost of a label. -/
def cost : Lab → ℕ
  | E => 12
  | R => 6
  | _ => 0

omit c in
theorem cost_sum (L : List Lab) : (L.map cost).sum = 12 * L.count E + 6 * L.count R := by
  induction L with
  | nil => simp
  | cons x L ih => cases x <;> simp [cost, ih] <;> omega

theorem PathCtx.inn_le {s : V} (hs : s ∈ mid)
    (h1 : ∀ x, ExtAt G pc (o :: (mid ++ [o'])) s x → (pc x).length ≠ 1) :
    inn G pc s ≤ cost (lab G pc o o' mid s) := by
  classical
  have hsl : s ∈ o :: (mid ++ [o']) := by simp [hs]
  by_cases hx : ∃ x, ExtAt G pc (o :: (mid ++ [o'])) s x
  · obtain ⟨x, hx⟩ := hx
    rw [inn_eq c.ctx c.mem hsl (c.out_le hs) hx]
    rcases wt_le (G := G) (h1 x hx) with h | h
    · have : lab G pc o o' mid s = R := by
        unfold lab
        rw [if_pos ⟨x, hx⟩, if_pos ⟨x, hx, h⟩]
      rw [h, this]; simp [cost]
    · have : lab G pc o o' mid s = E := by
        unfold lab
        rw [if_pos ⟨x, hx⟩, if_neg]
        rintro ⟨y, hy, h6⟩
        have := out_unique (c.out_le hs) hx.2.2 hy.2.2 hx.2.1 hy.2.1
        subst this
        omega
      rw [h, this]; simp [cost]
  · rw [inn_zero c.ctx c.mem hsl (fun x h => hx ⟨x, h⟩)]
    exact Nat.zero_le _

theorem PathCtx.score : 60 + (mid.map (inn G pc)).sum < 10 * (mid.length + 2)
    + 12 * (out G (o :: (mid ++ [o'])) o + out G (o :: (mid ++ [o'])) o') := by
  have hf := c.out_first
  have hl := c.out_last
  by_cases hs : ∃ s ∈ mid, ∃ x, ExtAt G pc (o :: (mid ++ [o'])) s x ∧ (pc x).length = 1
  · obtain ⟨s, hs, x, hx, h1⟩ := hs
    have v1 := c.ctx.mem_pc x
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h1
    have hyx : pc x = [x] := by
      rw [hy] at v1 ⊢
      simp at v1
      rw [v1]
    obtain ⟨p, q, hpq⟩ := single_adj c.ctx.opt (v := x) (y := s) (hyx ▸ c.ctx.pc_mem x) c.mem
      (hyx ▸ c.pc_ne hx.2.2) (by simp [hs]) hx.2.1.symm
    have hmid : mid = [s] := by
      have hlen := congrArg List.length hpq
      simp at hlen
      obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by omega : mid.length = 1)
      simp at hs
      rw [hs]
    subst hmid
    have hinn : inn G pc s = 17 := by
      rw [inn_eq c.ctx c.mem (by simp) (c.out_le hs) hx, wt_single h1]
    have hA : ([s].map (lab G pc o o' [s])).count A = 0 := by
      rw [List.count_eq_zero]
      intro h
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      exact ((c.lab_A hs).mp h.symm).2 (by simp)
    have hB : ([s].map (lab G pc o o' [s])).count B = 0 := by
      rw [List.count_eq_zero]
      intro h
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      exact ((c.lab_B hs).mp h.symm).2 (by simp)
    rw [hA] at hf
    rw [hB] at hl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hinn, List.length_cons,
      List.length_nil]
    omega
  · push Not at hs
    have hsum : (mid.map (inn G pc)).sum ≤ ((mid.map (lab G pc o o' mid)).map cost).sum := by
      rw [List.map_map]
      exact List.sum_le_sum fun s h => c.inn_le h (hs s h)
    rw [cost_sum] at hsum
    have hb := label_bound _ c.rule c.noEEE c.head_ne c.last_ne c.count_A_le c.count_B_le
    rw [List.length_map] at hb
    omega

end Path

theorem inn_v1 (c : Ctx G ps pc) {s : V} (h : IsV1 G (pc s) s) : inn G pc s = 0 :=
  inn_end c (c.v1_end h)

/-- Every piece has positive score. -/
theorem score (c : Ctx G ps pc) (hc : G.Connected) (h2 : 2 ≤ ps.length) {l : List V}
    (hl : l ∈ ps) : 60 + (l.map (inn G pc)).sum < 10 * l.length + (l.map (outw G pc)).sum := by
  classical
  have hne := (c.opt.cover.1 l hl).1
  have hnd := c.nodup hl
  by_cases h1 : l.length = 1
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
    have hpc : pc v = [v] := c.pc_eq hl (by simp)
    have hv1 : IsV1 G (pc v) v := by rw [hpc]; exact ⟨by simp, Or.inr (Or.inl (by simp))⟩
    have ho : out G [v] v = 3 := by
      have h := out_add (l := [v]) (c.deg v)
      have : G.neighborFinset v ∩ [v].toFinset = ∅ := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
          List.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro hw rfl
        exact G.loopless.irrefl _ hw
      rw [this] at h
      simpa using h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil, inn_v1 c hv1, outw_v1 hv1]
    rw [hpc, wt_single (by simp), ho]
    omega
  by_cases hh : IsHam G l
  · have hv1 : ∀ v ∈ l, IsV1 G (pc v) v := fun v hv => by
      rw [c.pc_eq hl hv]; exact ⟨hv, Or.inl hh⟩
    have hin : (l.map (inn G pc)).sum = 0 := by
      rw [List.sum_eq_zero]
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      exact inn_v1 c (hv1 v hv)
    have hout : (l.map (outw G pc)).sum = wt G l * outl G l := by
      rw [outl, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
      rw [outw_v1 (hv1 v hv), c.pc_eq hl hv]
    rw [hin, hout]
    have hge := hh.1
    have hpos : 1 ≤ outl G l := by
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil l hne
      obtain ⟨m, hm, hml⟩ : ∃ m ∈ ps, m ≠ l := by
        by_contra hcon
        push Not at hcon
        have hndp : ps.Nodup := by
          refine List.nodup_iff_count_le_one.mpr fun x => ?_
          by_contra hx
          push Not at hx
          have hxm : x ∈ ps := List.count_pos_iff.mp (by omega)
          have h' := (List.perm_cons_erase hxm).flatten.nodup_iff.mp c.opt.cover.2.1
          rw [List.flatten_cons, List.nodup_append] at h'
          have hx' : x ∈ ps.erase x := by
            rw [← List.count_pos_iff, List.count_erase_self]; omega
          obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil x (c.opt.cover.1 x hxm).1
          exact h'.2.2 y hy y (List.mem_flatten.mpr ⟨x, hx', hy⟩) rfl
        match ps, h2, hndp, hcon with
        | a :: b :: t, _, hndp, hcon =>
          have e1 := hcon a (by simp)
          have e2 := hcon b (by simp)
          simp [e1, e2] at hndp
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil m (c.opt.cover.1 m hm).1
      have hwl : w ∉ l := fun h => hml (piece_unique c.opt.cover hm hl hw h)
      obtain ⟨x, y, hx, hy, hxy⟩ := crossing hc hu hwl
      have := card_le_outl hnd (S := {x}) (fun v hv => by
        simp only [Finset.mem_singleton] at hv
        subst hv
        exact ⟨hx, one_le_out hy hxy⟩)
      simpa using this
    have hw : wt G l = if 4 ≤ l.length ∧ 3 ≤ outl G l then 6 else 12 := by
      unfold wt
      rw [if_neg h1]
      simp [hh]
    rw [hw]
    by_cases h3 : l.length = 3
    · have := outl_three hnd h3 c.deg
      rw [if_neg (by omega)]
      omega
    by_cases h4 : l.length = 4
    · obtain ⟨k, hk⟩ := outl_four hh hnd h4 c.deg
      split_ifs <;> omega
    · split_ifs <;> omega
  · obtain ⟨o, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have ht : t ≠ [] := by rintro rfl; simp at h1
    obtain ⟨mid, o', rfl⟩ : ∃ mid o', t = mid ++ [o'] :=
      ⟨t.dropLast, t.getLast ht, (List.dropLast_append_getLast ht).symm⟩
    have pctx : PathCtx G ps pc o mid o' := ⟨c, hl, hh⟩
    have hs := pctx.score
    have hw := wt_not_ham h1 hh
    have hpo : pc o = o :: (mid ++ [o']) := c.pc_eq hl (by simp)
    have hpo' : pc o' = o :: (mid ++ [o']) := c.pc_eq hl (by simp)
    have v1 : IsV1 G (pc o) o := by rw [hpo]; exact ⟨by simp, Or.inr (Or.inl (by simp))⟩
    have v2 : IsV1 G (pc o') o' := by
      rw [hpo']
      refine ⟨by simp, Or.inr (Or.inr ?_)⟩
      rw [show o :: (mid ++ [o']) = (o :: mid) ++ [o'] by simp]
      exact last_append _ _
    have e1 := outw_v1 v1
    have e2 := outw_v1 v2
    rw [hpo, hw] at e1
    rw [hpo', hw] at e2
    simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append,
      List.sum_nil, List.length_cons, List.length_append, List.length_nil, inn_v1 c v1,
      inn_v1 c v2, e1, e2]
    omega

end CubicEq
