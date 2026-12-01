import CubicEq.Main

/-! The connected cubic graphs with at most six vertices: `K₄`, `K₃,₃` and the prism. -/

set_option linter.unusedSectionVars false

namespace CubicEq

/-- The prism `K₃ □ K₂`: triangles `012`, `345`, and rungs `03`, `14`, `25`. -/
def prism : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel prism.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)))

/-- `K₃,₃`: even against odd. -/
def k33 : SimpleGraph (Fin 6) where
  Adj i j := i.val % 2 ≠ j.val % 2
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel k33.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val % 2 ≠ j.val % 2))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem iso_of {n : ℕ} {H : SimpleGraph (Fin n)} (e : Fin n → V) (hn : Fintype.card V = n)
    (hinj : Function.Injective e) (h : ∀ i j, G.Adj (e i) (e j) ↔ H.Adj i j) :
    Nonempty (G ≃g H) := by
  have hb : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj, by simp [hn]⟩
  exact ⟨(SimpleGraph.Iso.symm ⟨Equiv.ofBijective e hb, fun {i j} => h i j⟩)⟩

theorem card_even_lt (hd : ∀ v, G.degree v = 3) [Nonempty V] :
    4 ≤ Fintype.card V ∧ Even (Fintype.card V) := by
  constructor
  · have := G.degree_lt_card_verts (Classical.arbitrary V)
    rw [hd] at this
    omega
  · have h := G.sum_degrees_eq_twice_card_edges
    simp only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    rw [Nat.even_iff]
    omega

theorem iso_top (hd : ∀ v, G.degree v = 3) (hn : Fintype.card V = 4) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have hadj : ∀ v w, v ≠ w → G.Adj v w := by
    intro v w hne
    by_contra hno
    have hsub : G.neighborFinset v ⊆ Finset.univ \ {v, w} := by
      intro x hx
      have hx : G.Adj v x := by simpa using hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hx.ne', fun h => hno (h ▸ hx)⟩
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hd, Finset.card_sdiff_of_subset (by simp),
      Finset.card_univ, hn, Finset.card_pair hne] at this
    omega
  have e := (Fintype.equivFinOfCardEq hn).symm
  refine iso_of e hn e.injective fun i j => ?_
  rw [SimpleGraph.top_adj]
  exact ⟨fun h hij => h.ne (congrArg e hij), fun h => hadj _ _ fun h' => h (e.injective h')⟩

theorem iso_six (hc : G.Connected) (hd : ∀ v, G.degree v = 3) (hn : Fintype.card V = 6) :
    Nonempty (G ≃g k33) ∨ Nonempty (G ≃g prism) := by
  classical
  obtain ⟨u, v, huv, hD⟩ := exists_pair hc hd (by omega)
  have huniv : G.neighborFinset u ∪ G.neighborFinset v = Finset.univ := by
    ext w
    obtain ⟨x, hx, hwx⟩ := hD w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_univ, iff_true]
    rcases hx with rfl | rfl
    · exact .inl hwx.symm
    · exact .inr hwx.symm
  have hdis : ∀ w, G.Adj u w → ¬ G.Adj v w := by
    have h := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    rw [huniv, Finset.card_univ, hn, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, hd, hd] at h
    have h0 : G.neighborFinset u ∩ G.neighborFinset v = ∅ := by
      rw [← Finset.card_eq_zero]; omega
    intro w h1 h2
    have : w ∈ G.neighborFinset u ∩ G.neighborFinset v := by simp [h1, h2]
    simp [h0] at this
  have pair : ∀ x y, G.Adj x y → ∃ a b, a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ G.Adj x a ∧ G.Adj x b := by
    intro x y hxy
    have h2 : ((G.neighborFinset x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (by simpa using hxy),
        SimpleGraph.card_neighborFinset_eq_degree, hd]
    obtain ⟨a, b, hab, hN⟩ := Finset.card_eq_two.mp h2
    have ha : a ∈ (G.neighborFinset x).erase y := by rw [hN]; simp
    have hb : b ∈ (G.neighborFinset x).erase y := by rw [hN]; simp
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ha hb
    exact ⟨a, b, hab, ha.1, hb.1, ha.2, hb.2⟩
  obtain ⟨a, b, hab, hav, hbv, hua, hub⟩ := pair u v huv
  obtain ⟨c, d, hcd, hcu, hdu, hvc, hvd⟩ := pair v u huv.symm
  have hva := hdis a hua
  have hvb := hdis b hub
  have huc : ¬ G.Adj u c := fun h => hdis c h hvc
  have hud : ¬ G.Adj u d := fun h => hdis d h hvd
  have hac : a ≠ c := fun h => huc (h ▸ hua)
  have had : a ≠ d := fun h => hud (h ▸ hua)
  have hbc : b ≠ c := fun h => huc (h ▸ hub)
  have hbd : b ≠ d := fun h => hud (h ▸ hub)
  have hinj : Function.Injective ![u, v, a, b, c, d] := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [huv.ne, huv.ne', hua.ne, hua.ne', hub.ne, hub.ne', hvc.ne, hvc.ne', hvd.ne, hvd.ne',
        hab, hab.symm, hav, hav.symm, hbv, hbv.symm, hcd, hcd.symm, hcu, hcu.symm, hdu, hdu.symm,
        hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm]
  have hbij : Function.Bijective ![u, v, a, b, c, d] :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hn]⟩
  have hdeg : ∀ x, ∑ j : Fin 6, (if G.Adj x (![u, v, a, b, c, d] j) then 1 else 0) = 3 := by
    intro x
    have h1 := Equiv.sum_comp (Equiv.ofBijective _ hbij) fun w => if G.Adj x w then 1 else 0
    simp only [Equiv.ofBijective_apply] at h1
    rw [h1, ← hd x, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
      SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  have da := hdeg a
  have db := hdeg b
  have dc := hdeg c
  have dd := hdeg d
  have s1 : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  simp only [Fin.sum_univ_six, Matrix.cons_val, G.adj_comm b a, G.adj_comm c a, G.adj_comm d a,
    G.adj_comm c b, G.adj_comm d b, G.adj_comm d c, G.adj_comm a u, G.adj_comm b u,
    G.adj_comm c u, G.adj_comm d u, G.adj_comm a v, G.adj_comm b v, G.adj_comm c v,
    G.adj_comm d v, SimpleGraph.irrefl, hua, hub, huc, hud, hva, hvb, hvc, hvd, if_true,
    if_false] at da db dc dd
  by_cases xab : G.Adj a b <;> by_cases xac : G.Adj a c <;> by_cases xad : G.Adj a d <;>
    by_cases xbc : G.Adj b c <;> by_cases xbd : G.Adj b d <;> by_cases xcd : G.Adj c d <;>
    simp only [xab, xac, xad, xbc, xbd, xcd, if_true, if_false] at da db dc dd <;>
    first
    | omega
    | (right
       refine iso_of ![u, a, b, v, c, d] hn ?_ ?_
       · intro i j
         fin_cases i <;> fin_cases j <;>
           simp [huv.ne, huv.ne', hua.ne, hua.ne', hub.ne, hub.ne', hvc.ne, hvc.ne', hvd.ne,
             hvd.ne', hab, hab.symm, hav, hav.symm, hbv, hbv.symm, hcd, hcd.symm, hcu, hcu.symm,
             hdu, hdu.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm]
       · intro i j
         fin_cases i <;> fin_cases j <;>
           simp [prism, G.adj_comm b a, G.adj_comm c a, G.adj_comm d a,
             G.adj_comm c b, G.adj_comm d b, G.adj_comm d c, G.adj_comm a u, G.adj_comm b u,
             G.adj_comm c u, G.adj_comm d u, G.adj_comm a v, G.adj_comm b v, G.adj_comm c v,
             G.adj_comm d v, G.adj_comm v u, huv, hua, hub, huc, hud, hva, hvb, hvc, hvd,
             xab, xac, xad, xbc, xbd, xcd]
       done)
    | (right
       refine iso_of ![u, a, b, v, d, c] hn ?_ ?_
       · intro i j
         fin_cases i <;> fin_cases j <;>
           simp [huv.ne, huv.ne', hua.ne, hua.ne', hub.ne, hub.ne', hvc.ne, hvc.ne', hvd.ne,
             hvd.ne', hab, hab.symm, hav, hav.symm, hbv, hbv.symm, hcd, hcd.symm, hcu, hcu.symm,
             hdu, hdu.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm]
       · intro i j
         fin_cases i <;> fin_cases j <;>
           simp [prism, G.adj_comm b a, G.adj_comm c a, G.adj_comm d a,
             G.adj_comm c b, G.adj_comm d b, G.adj_comm d c, G.adj_comm a u, G.adj_comm b u,
             G.adj_comm c u, G.adj_comm d u, G.adj_comm a v, G.adj_comm b v, G.adj_comm c v,
             G.adj_comm d v, G.adj_comm v u, huv, hua, hub, huc, hud, hva, hvb, hvc, hvd,
             xab, xac, xad, xbc, xbd, xcd]
       done)
    | (left
       refine iso_of ![u, v, c, a, d, b] hn ?_ ?_
       · intro i j
         fin_cases i <;> fin_cases j <;>
           simp [huv.ne, huv.ne', hua.ne, hua.ne', hub.ne, hub.ne', hvc.ne, hvc.ne', hvd.ne,
             hvd.ne', hab, hab.symm, hav, hav.symm, hbv, hbv.symm, hcd, hcd.symm, hcu, hcu.symm,
             hdu, hdu.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm]
       · intro i j
         fin_cases i <;> fin_cases j <;>
           simp [k33, G.adj_comm b a, G.adj_comm c a, G.adj_comm d a,
             G.adj_comm c b, G.adj_comm d b, G.adj_comm d c, G.adj_comm a u, G.adj_comm b u,
             G.adj_comm c u, G.adj_comm d u, G.adj_comm a v, G.adj_comm b v, G.adj_comm c v,
             G.adj_comm d v, G.adj_comm v u, huv, hua, hub, huc, hud, hva, hvb, hvc, hvd,
             xab, xac, xad, xbc, xbd, xcd]
       done)

/-- **Equality `γ_t = 2p` holds, among connected cubic graphs, exactly for `K₄`, `K₃,₃` and the
prism `K₃ □ K₂`.** -/
theorem eq_iff_iso (hc : G.Connected) (hd : ∀ v, G.degree v = 3) :
    totalDomNum G = 2 * pathCoverNum G ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) ∨ Nonempty (G ≃g k33) ∨
        Nonempty (G ≃g prism) := by
  rw [eq_iff hc hd]
  constructor
  · intro hn
    have := hc.nonempty
    obtain ⟨h4, k, hk⟩ := card_even_lt hd
    rcases (show Fintype.card V = 4 ∨ Fintype.card V = 6 by omega) with h | h
    · exact .inl (iso_top hd h)
    · exact .inr (iso_six hc hd h)
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩) <;>
      · have := Fintype.card_congr e.toEquiv
        simp at this
        omega

end CubicEq

#print axioms CubicEq.eq_iff_iso
