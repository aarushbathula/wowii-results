import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! Path covers as lists of lists, minimum covers with fewest singletons, and the basic exchanges. -/

set_option linter.unusedSectionVars false

namespace CubicEq

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A path cover: nonempty lists of vertices, consecutive vertices adjacent, such that every
vertex of `G` occurs in exactly one position of exactly one list. -/
def IsPathCover (G : SimpleGraph V) (ps : List (List V)) : Prop :=
  (∀ l ∈ ps, l ≠ [] ∧ l.IsChain G.Adj) ∧ ps.flatten.Nodup ∧ ∀ v, v ∈ ps.flatten

/-- The path covering number. -/
noncomputable def pathCoverNum (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ ps : List (List V), IsPathCover G ps ∧ ps.length = k}

theorem pathCoverNum_attained (G : SimpleGraph V) :
    ∃ ps : List (List V), IsPathCover G ps ∧ ps.length = pathCoverNum G := by
  have hne : {k | ∃ ps : List (List V), IsPathCover G ps ∧ ps.length = k}.Nonempty := by
    refine ⟨_, (Finset.univ : Finset V).toList.map fun v => [v], ⟨?_, ?_, ?_⟩, rfl⟩
    · intro l hl
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
      simp
    · have : ((Finset.univ : Finset V).toList.map fun v => [v]).flatten
          = (Finset.univ : Finset V).toList := by
        induction (Finset.univ : Finset V).toList <;> simp_all
      rw [this]; exact Finset.nodup_toList _
    · intro v
      simp
  exact Nat.sInf_mem hne

theorem pathCoverNum_le {ps : List (List V)} (h : IsPathCover G ps) :
    pathCoverNum G ≤ ps.length := Nat.sInf_le ⟨ps, h, rfl⟩

/-- The number of one-vertex paths. -/
def singles (ps : List (List V)) : ℕ := ps.countP fun l => l.length = 1

/-- A minimum path cover with fewest one-vertex paths. -/
structure Opt (G : SimpleGraph V) (ps : List (List V)) : Prop where
  cover : IsPathCover G ps
  len : ps.length = pathCoverNum G
  min : ∀ qs, IsPathCover G qs → qs.length = pathCoverNum G → singles ps ≤ singles qs

theorem exists_opt (G : SimpleGraph V) : ∃ ps, Opt G ps := by
  classical
  have h : ∃ k, ∃ ps : List (List V), IsPathCover G ps ∧ ps.length = pathCoverNum G ∧
      singles ps = k := by
    obtain ⟨ps, h1, h2⟩ := pathCoverNum_attained G
    exact ⟨_, ps, h1, h2, rfl⟩
  obtain ⟨ps, h1, h2, h3⟩ := Nat.find_spec h
  refine ⟨ps, h1, h2, fun qs hq hl => ?_⟩
  rw [h3]
  exact Nat.find_min' h ⟨qs, hq, hl, rfl⟩

theorem replace {ps a rest B : List (List V)} (h : IsPathCover G ps) (hp : ps.Perm (a ++ rest))
    (hB : ∀ l ∈ B, l ≠ [] ∧ l.IsChain G.Adj) (hperm : B.flatten.Perm a.flatten) :
    IsPathCover G (B ++ rest) := by
  have hfl : (B ++ rest).flatten.Perm ps.flatten := by
    refine List.Perm.trans ?_ hp.symm.flatten
    rw [List.flatten_append, List.flatten_append]
    exact hperm.append_right _
  refine ⟨?_, hfl.nodup_iff.mpr h.2.1, fun v => hfl.mem_iff.mpr (h.2.2 v)⟩
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact hB l hl
  · exact h.1 l (hp.mem_iff.mpr (List.mem_append_right _ hl))

theorem chain_rev {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp fun _ _ h => h.symm

/-- Join two paths at their heads. -/
theorem chain_join {v w : V} {t s : List V} (h1 : (v :: t).IsChain G.Adj)
    (h2 : (w :: s).IsChain G.Adj) (h : G.Adj v w) :
    ((v :: t).reverse ++ w :: s).IsChain G.Adj := by
  refine (chain_rev h1).append h2 ?_
  intro x hx y hy
  simp at hx hy
  subst hx; subst hy
  exact h

theorem piece_unique {ps : List (List V)} (h : IsPathCover G ps) {l m : List V} (hl : l ∈ ps)
    (hm : m ∈ ps) {v : V} (h1 : v ∈ l) (h2 : v ∈ m) : l = m := by
  by_contra hne
  have hp := List.perm_cons_erase hl
  have hm' : m ∈ ps.erase l := (List.mem_erase_of_ne (Ne.symm hne)).mpr hm
  have hnd := hp.flatten.nodup_iff.mp h.2.1
  rw [List.flatten_cons, List.nodup_append] at hnd
  exact hnd.2.2 v h1 v (List.mem_flatten.mpr ⟨m, hm', h2⟩) rfl

theorem piece_nodup {ps : List (List V)} (h : IsPathCover G ps) {l : List V} (hl : l ∈ ps) :
    l.Nodup := by
  have hnd := (List.perm_cons_erase hl).flatten.nodup_iff.mp h.2.1
  rw [List.flatten_cons, List.nodup_append] at hnd
  exact hnd.1

/-- `v` is an end of some Hamiltonian path of the piece `l`. -/
def IsEnd (G : SimpleGraph V) (l : List V) (v : V) : Prop :=
  ∃ t, (v :: t).Perm l ∧ (v :: t).IsChain G.Adj

theorem perm_two {ps : List (List V)} {l m : List V} (hl : l ∈ ps) (hm : m ∈ ps) (hne : l ≠ m) :
    ∃ rest, ps.Perm ([l, m] ++ rest) := by
  have hm' : m ∈ ps.erase l := (List.mem_erase_of_ne (Ne.symm hne)).mpr hm
  exact ⟨(ps.erase l).erase m, (List.perm_cons_erase hl).trans
    ((List.perm_cons_erase hm').cons l)⟩

theorem perm_three {ps : List (List V)} {l m k : List V} (hl : l ∈ ps) (hm : m ∈ ps) (hk : k ∈ ps)
    (h1 : l ≠ m) (h2 : l ≠ k) (h3 : m ≠ k) : ∃ rest, ps.Perm ([l, m, k] ++ rest) := by
  have hm' : m ∈ ps.erase l := (List.mem_erase_of_ne (Ne.symm h1)).mpr hm
  have hk' : k ∈ (ps.erase l).erase m := (List.mem_erase_of_ne (Ne.symm h3)).mpr
    ((List.mem_erase_of_ne (Ne.symm h2)).mpr hk)
  exact ⟨((ps.erase l).erase m).erase k, (List.perm_cons_erase hl).trans
    (((List.perm_cons_erase hm').trans ((List.perm_cons_erase hk').cons m)).cons l)⟩

section Exchange

variable {ps : List (List V)}

/-- No cover has fewer paths than an optimal one. -/
theorem no_shorter (h : Opt G ps) {a rest B : List (List V)} (hp : ps.Perm (a ++ rest))
    (hB : ∀ l ∈ B, l ≠ [] ∧ l.IsChain G.Adj) (hperm : B.flatten.Perm a.flatten)
    (hlen : B.length < a.length) : False := by
  have h1 := pathCoverNum_le (replace h.cover hp hB hperm)
  have h2 := hp.length_eq
  rw [h.len] at h2
  simp only [List.length_append] at h1 h2
  omega

/-- Ends of different pieces are not adjacent. -/
theorem ends_not_adj (h : Opt G ps) {l m : List V} (hl : l ∈ ps) (hm : m ∈ ps) (hne : l ≠ m)
    {v w : V} (hv : IsEnd G l v) (hw : IsEnd G m w) : ¬ G.Adj v w := by
  intro hadj
  obtain ⟨t, ht, hct⟩ := hv
  obtain ⟨s, hs, hcs⟩ := hw
  obtain ⟨rest, hp⟩ := perm_two hl hm hne
  refine no_shorter h hp (B := [(v :: t).reverse ++ w :: s]) ?_ ?_ (by simp)
  · intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨by simp, chain_join hct hcs hadj⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact ((List.reverse_perm _).trans ht).append hs

/-- Splitting a path between `u` and `u'` and attaching the halves to two other pieces. -/
theorem no_split (h : Opt G ps) {l m k : List V} (hl : l ∈ ps) (hm : m ∈ ps) (hk : k ∈ ps)
    (h1 : l ≠ m) (h2 : l ≠ k) (h3 : m ≠ k) {a b : List V} {u u' v w : V}
    (hsp : l = a ++ u :: u' :: b) (hv : IsEnd G m v) (hw : IsEnd G k w) (ha : G.Adj u v)
    (hb : G.Adj u' w) : False := by
  obtain ⟨t, ht, hct⟩ := hv
  obtain ⟨s, hs, hcs⟩ := hw
  obtain ⟨rest, hp⟩ := perm_three hl hm hk h1 h2 h3
  have hchain := (h.cover.1 l hl).2
  rw [hsp, List.isChain_append_cons_cons] at hchain
  have hA : (u :: a.reverse).IsChain G.Adj := by
    have := chain_rev hchain.1
    rwa [List.reverse_append, List.reverse_singleton, List.singleton_append] at this
  refine no_shorter h hp
    (B := [(u :: a.reverse).reverse ++ v :: t, (u' :: b).reverse ++ w :: s]) ?_ ?_ (by simp)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by simp, chain_join hA hct ha⟩
    · exact ⟨by simp, chain_join hchain.2.2 hcs hb⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    have e1 : ((u :: a.reverse).reverse).Perm (a ++ [u]) := by simp
    have e2 : ((u' :: b).reverse).Perm (u' :: b) := List.reverse_perm _
    have e3 : l.Perm ((a ++ [u]) ++ (u' :: b)) := by rw [hsp]; simp
    calc _ = ((u :: a.reverse).reverse ++ v :: t) ++ ((u' :: b).reverse ++ w :: s) := rfl
      List.Perm _ (((a ++ [u]) ++ m) ++ ((u' :: b) ++ k)) :=
        (e1.append ht).append (e2.append hs)
      List.Perm _ (((a ++ [u]) ++ (u' :: b)) ++ (m ++ k)) := by
        simp only [List.append_assoc]
        refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
      List.Perm _ (l ++ (m ++ k)) := e3.symm.append_right _

/-- Inserting a piece between consecutive vertices `u`, `u'`. -/
theorem no_insert (h : Opt G ps) {l m : List V} (hl : l ∈ ps) (hm : m ∈ ps) (h1 : l ≠ m)
    {a b : List V} {u u' v w : V} {t : List V} (hsp : l = a ++ u :: u' :: b)
    (ht : (v :: t).Perm m) (hct : (v :: t).IsChain G.Adj) (hlast : w ∈ (v :: t).getLast?)
    (ha : G.Adj u v) (hb : G.Adj u' w) : False := by
  obtain ⟨rest, hp⟩ := perm_two hl hm h1
  have hchain := (h.cover.1 l hl).2
  rw [hsp, List.isChain_append_cons_cons] at hchain
  have hA : (u :: a.reverse).IsChain G.Adj := by
    have := chain_rev hchain.1
    rwa [List.reverse_append, List.reverse_singleton, List.singleton_append] at this
  have hC : (v :: (t ++ u' :: b)).IsChain G.Adj := by
    have := hct.append hchain.2.2 (fun x hx y hy => by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [Option.mem_def] at hx hlast
      rw [hlast, Option.some.injEq] at hx
      subst hx; subst hy
      exact hb.symm)
    simpa using this
  refine no_shorter h hp (B := [(u :: a.reverse).reverse ++ v :: (t ++ u' :: b)]) ?_ ?_ (by simp)
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨by simp, chain_join hA hC ha⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    have e3 : l.Perm ((a ++ [u]) ++ (u' :: b)) := by rw [hsp]; simp
    calc _ = ((a ++ [u]) ++ ((v :: t) ++ (u' :: b))) := by simp
      List.Perm _ ((a ++ [u]) ++ (m ++ (u' :: b))) := (ht.append_right _).append_left _
      List.Perm _ ((a ++ [u]) ++ ((u' :: b) ++ m)) := List.perm_append_comm.append_left _
      List.Perm _ (l ++ m) := by rw [← List.append_assoc]; exact e3.symm.append_right _

/-- A neighbour of a one-vertex path is the middle of a three-vertex path. -/
theorem single_adj (h : Opt G ps) {l : List V} {v y : V} (hv : [v] ∈ ps) (hl : l ∈ ps)
    (hne : l ≠ [v]) (hy : y ∈ l) (hadj : G.Adj v y) : ∃ x z, l = [x, y, z] := by
  obtain ⟨a, b, hsp⟩ := List.append_of_mem hy
  have hch := (h.cover.1 l hl).2
  have hvend : IsEnd G [v] v := ⟨[], List.Perm.refl _, by simp⟩
  have hyend : ¬ IsEnd G l y := fun hy => ends_not_adj h hl hv hne hy hvend hadj.symm
  have hyb : (y :: b).IsChain G.Adj := by rw [hsp] at hch; exact hch.right_of_append
  have hay : (a ++ [y]).IsChain G.Adj := by
    rw [hsp, show a ++ y :: b = (a ++ [y]) ++ b by simp] at hch; exact hch.left_of_append
  obtain ⟨rest, hp⟩ := perm_two hl hv hne
  have key : ∀ B : List (List V), B.length = 2 → (∀ k ∈ B, k ≠ [] ∧ k.IsChain G.Adj) →
      B.flatten.Perm ([l, [v]].flatten) → 1 ≤ B.countP fun k => k.length = 1 := by
    intro B hB hch' hperm
    have hc := replace h.cover hp hch' hperm
    have hlen : (B ++ rest).length = pathCoverNum G := by
      rw [← h.len, hp.length_eq]; simp [hB]; omega
    have := h.min _ hc hlen
    have h2 : singles ps = ([l, [v]] ++ rest).countP fun k => k.length = 1 := hp.countP_eq _
    rw [h2] at this
    simp only [singles, List.countP_append] at this
    have h3 : 1 ≤ [l, [v]].countP fun k => k.length = 1 := by simp [List.countP_cons]
    omega
  have hperm0 : ([l, [v]].flatten).Perm (a ++ y :: b ++ [v]) := by rw [hsp]; simp
  -- a has exactly one element
  have hb0 : b ≠ [] := by
    rintro rfl
    refine hyend ⟨a.reverse, ?_, ?_⟩
    · rw [hsp]
      have := (List.reverse_perm (a ++ [y]))
      simpa using this
    · have := chain_rev hay
      simpa using this
  have ha0 : a ≠ [] := by
    rintro rfl
    exact hyend ⟨b, by rw [hsp]; simp, hyb⟩
  have ha1 : a.length = 1 := by
    by_contra hcon
    have hvyb : (v :: y :: b).IsChain G.Adj := by
      rw [List.isChain_cons_cons]; exact ⟨hadj, hyb⟩
    have := key [a, v :: y :: b] rfl (by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact ⟨ha0, hay.left_of_append⟩
      · exact ⟨by simp, hvyb⟩) (by
      refine List.Perm.trans ?_ hperm0.symm
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [List.append_assoc]
      refine List.Perm.append_left _ ?_
      exact (List.perm_append_singleton v (y :: b)).symm)
    simp [List.countP_cons, hcon] at this
  have hb1 : b.length = 1 := by
    by_contra hcon
    have hayv : (a ++ [y] ++ [v]).IsChain G.Adj := by
      refine hay.append (by simp) ?_
      intro p hp' q hq
      simp at hp' hq
      subst hp'; subst hq
      exact hadj.symm
    have := key [a ++ [y] ++ [v], b] rfl (by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact ⟨by simp, hayv⟩
      · exact ⟨hb0, (show ([y] ++ k).IsChain G.Adj from hyb).right_of_append⟩) (by
      refine List.Perm.trans ?_ hperm0.symm
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      refine List.Perm.append_left _ ?_
      simp only [List.singleton_append, List.cons_append, List.nil_append]
      exact (List.perm_append_singleton v b).symm.cons y)
    simp [List.countP_cons, hcon] at this
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ha1
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hb1
  exact ⟨x, z, by simpa using hsp⟩

end Exchange

end CubicEq
