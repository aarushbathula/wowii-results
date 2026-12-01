import CubicEq.Classify
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-! Checks that the definitions say what they should. Not used by the theorem. -/

namespace CubicEq

/-- Path covering number 1 means a Hamiltonian path. -/
example {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    pathCoverNum G = 1 ↔ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  constructor
  · intro h
    obtain ⟨ps, hc, hl⟩ := pathCoverNum_attained G
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp (hl.trans h)
    obtain ⟨hne, hch⟩ := hc.1 l (by simp)
    have hnd := hc.2.1
    have hall := hc.2.2
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hnd hall
    have key : ∀ (l : List V) (hne : l ≠ []), l.IsChain G.Adj →
        ∃ (u v : V) (p : G.Walk u v), p.support = l := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a t ih =>
        intro _ hch
        rcases t with _ | ⟨b, t⟩
        · exact ⟨a, a, .nil, rfl⟩
        · obtain ⟨u, v, p, hp⟩ := ih (by simp) (List.isChain_cons_cons.mp hch).2
          have hu : u = b := by
            cases p <;> simp_all
          subst hu
          exact ⟨a, v, .cons (List.isChain_cons_cons.mp hch).1 p, by simp [hp]⟩
    obtain ⟨u, v, p, hp⟩ := key l hne hch
    refine ⟨u, v, p, fun x => ?_⟩
    rw [hp]
    exact List.count_eq_one_of_mem hnd (hall x)
  · rintro ⟨u, v, p, hp⟩
    refine le_antisymm (pathCoverNum_le (ps := [p.support]) ⟨?_, ?_, ?_⟩) (one_le_pathCoverNum G)
    · intro l hl
      rw [List.mem_singleton.mp hl]
      exact ⟨p.support_ne_nil, p.isChain_adj_support⟩
    · simpa using hp.isPath.support_nodup
    · intro x
      simpa using hp.mem_support x

/-- With no edges the path covering number is the number of vertices. -/
example : pathCoverNum (⊥ : SimpleGraph (Fin 3)) = 3 := by
  refine le_antisymm (pathCoverNum_le (ps := [[0], [1], [2]]) ?_) ?_
  · refine ⟨by simp, by decide, by decide⟩
  · obtain ⟨ps, hc, hl⟩ := pathCoverNum_attained (⊥ : SimpleGraph (Fin 3))
    rw [← hl]
    have hone : ∀ l ∈ ps, l.length ≤ 1 := by
      intro l h
      have := (hc.1 l h).2
      rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp
      · simp
      · exact absurd (List.isChain_cons_cons.mp this).1 (by simp)
    have hsum : ps.flatten.length ≤ ps.length := by
      clear hl hc
      induction ps with
      | nil => simp
      | cons l ps ih =>
        have h1 := hone l (by simp)
        have h2 := ih fun m hm => hone m (by simp [hm])
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        omega
    have huniv : ps.flatten.toFinset = Finset.univ := by
      ext v; simpa using hc.2.2 v
    have hcard := List.toFinset_card_of_nodup hc.2.1
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega

def cube : SimpleGraph (Fin 8) where
  Adj i j := (i.val ^^^ j.val) ∈ [1, 2, 4]
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel cube.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val ^^^ j.val) ∈ [1, 2, 4]))

theorem conn_of {n : ℕ} {G : SimpleGraph (Fin (n + 1))} (f : Fin (n + 1) → Fin (n + 1))
    (hf : ∀ v, v = 0 ∨ (G.Adj v (f v) ∧ f v < v)) : G.Connected := by
  have h : ∀ k : ℕ, ∀ v : Fin (n + 1), v.val = k → G.Reachable v 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      rcases hf v with rfl | ⟨h1, h2⟩
      · exact .refl _
      · exact h1.reachable.trans (ih (f v).val (by have : (f v).val < v.val := h2; omega) _ rfl)
  exact ⟨fun u v => (h _ u rfl).trans (h _ v rfl).symm⟩

example : totalDomNum (⊤ : SimpleGraph (Fin 4)) = 2 * pathCoverNum (⊤ : SimpleGraph (Fin 4)) :=
  (eq_iff (conn_of (fun v => if v = 0 then 0 else 0) (by decide)) (by decide)).mpr (by simp)

example : totalDomNum prism = 2 * pathCoverNum prism :=
  (eq_iff (conn_of ![0, 0, 0, 0, 3, 3] (by decide)) (by decide)).mpr (by simp)

example : totalDomNum k33 = 2 * pathCoverNum k33 :=
  (eq_iff (conn_of ![0, 0, 1, 0, 1, 0] (by decide)) (by decide)).mpr (by simp)

/-- The cube has eight vertices, so equality fails. -/
example : totalDomNum cube ≠ 2 * pathCoverNum cube := fun h =>
  absurd ((eq_iff (conn_of ![0, 0, 0, 2, 0, 4, 4, 6] (by decide)) (by decide)).mp h) (by simp)

end CubicEq
