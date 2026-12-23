import Target
import Mathlib.GroupTheory.Perm.Cycle.Factors

private def gmPermEdges {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ (σ e.1 = e.2 ∨ σ e.2 = e.1)

private def gmIsValidPerm {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, σ i ≠ i → (G.edgeColor (σ i) i).isSome = true

private def gmIsRawCover {n : ℕ} (edges : Finset (Fin n × Fin n)) : Prop :=
  (∀ edge ∈ edges, edge.1 < edge.2) ∧
  (∀ i, GobelMisraColoredGraph.coverDegree edges i ≤ 2) ∧
  (∀ edge ∈ edges, GobelMisraColoredGraph.coverDegree edges edge.1 = 1 ↔
    GobelMisraColoredGraph.coverDegree edges edge.2 = 1)

private noncomputable def gmNeighbors {n : ℕ} (edges : Finset (Fin n × Fin n)) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (GobelMisraColoredGraph.coverAdj edges i)

private lemma gmCoverDegree_eq_card_neighbors {n : ℕ}
    (edges : Finset (Fin n × Fin n)) (i : Fin n) :
    GobelMisraColoredGraph.coverDegree edges i = (gmNeighbors edges i).card := by
  classical
  simp [GobelMisraColoredGraph.coverDegree, gmNeighbors]

private lemma gmCoverAdj_symm {n : ℕ} {edges : Finset (Fin n × Fin n)} {i j : Fin n}
    (h : GobelMisraColoredGraph.coverAdj edges i j) :
    GobelMisraColoredGraph.coverAdj edges j i := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

private lemma gmCoverAdj_ne {n : ℕ} {edges : Finset (Fin n × Fin n)}
    (hlt : ∀ e ∈ edges, e.1 < e.2) {i j : Fin n}
    (h : GobelMisraColoredGraph.coverAdj edges i j) : i ≠ j := by
  rcases h with h | h
  · exact ne_of_lt (hlt _ h)
  · exact ne_of_gt (hlt _ h)

private lemma gmCoverAdj_permEdges {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    GobelMisraColoredGraph.coverAdj (gmPermEdges σ) i j ↔
      j ≠ i ∧ (j = σ i ∨ j = σ⁻¹ i) := by
  simp only [GobelMisraColoredGraph.coverAdj, gmPermEdges, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro (⟨hij, h⟩ | ⟨hji, h⟩)
    · refine ⟨ne_of_gt hij, ?_⟩
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [← h]; simp)
    · refine ⟨ne_of_lt hji, ?_⟩
      rcases h with h | h
      · exact Or.inr (by rw [← h]; simp)
      · exact Or.inl h.symm
  · rintro ⟨hne, h | h⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hlt, Or.inr h.symm⟩
      · exact Or.inl ⟨hgt, Or.inl h.symm⟩
    · have hσ : σ j = i := by rw [h]; simp
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hlt, Or.inl hσ⟩
      · exact Or.inl ⟨hgt, Or.inr hσ⟩

private lemma gmNeighbors_permEdges_fix {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (h : σ i = i) : gmNeighbors (gmPermEdges σ) i = ∅ := by
  classical
  ext j
  simp only [gmNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, gmCoverAdj_permEdges]
  rintro ⟨hne, rfl | rfl⟩
  · exact hne h
  · exact hne ((Equiv.symm_apply_eq σ).mpr h.symm)

private lemma gmNeighbors_permEdges_invol {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (h1 : σ i ≠ i) (h2 : σ (σ i) = i) :
    gmNeighbors (gmPermEdges σ) i = {σ i} := by
  classical
  have hinv : σ⁻¹ i = σ i := (Equiv.symm_apply_eq σ).mpr h2.symm
  ext j
  simp only [gmNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    gmCoverAdj_permEdges, hinv, or_self]
  exact ⟨fun ⟨_, hj⟩ => hj, fun hj => ⟨hj ▸ h1, hj⟩⟩

private lemma gmNeighbors_permEdges_cyc {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (h1 : σ i ≠ i) (_h2 : σ (σ i) ≠ i) :
    gmNeighbors (gmPermEdges σ) i = {σ i, σ⁻¹ i} := by
  classical
  have hinv_ne : σ⁻¹ i ≠ i := by
    intro heq
    exact h1 ((Equiv.symm_apply_eq σ).mp heq).symm
  ext j
  simp only [gmNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, gmCoverAdj_permEdges]
  exact ⟨fun ⟨_, hj⟩ => hj, fun hj => ⟨by rcases hj with rfl | rfl <;> assumption, hj⟩⟩

private lemma gmCoverDegree_permEdges_eq_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    GobelMisraColoredGraph.coverDegree (gmPermEdges σ) i = 0 ↔ σ i = i := by
  rw [gmCoverDegree_eq_card_neighbors]
  by_cases h1 : σ i = i
  · simp [gmNeighbors_permEdges_fix σ h1, h1]
  · by_cases h2 : σ (σ i) = i
    · simp [gmNeighbors_permEdges_invol σ h1 h2, h1]
    · simp [gmNeighbors_permEdges_cyc σ h1 h2, h1]

private lemma gmCoverDegree_permEdges_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    GobelMisraColoredGraph.coverDegree (gmPermEdges σ) i = 1 ↔ σ i ≠ i ∧ σ (σ i) = i := by
  rw [gmCoverDegree_eq_card_neighbors]
  by_cases h1 : σ i = i
  · simp [gmNeighbors_permEdges_fix σ h1, h1]
  · by_cases h2 : σ (σ i) = i
    · simp [gmNeighbors_permEdges_invol σ h1 h2, h1, h2]
    · have hne : σ i ≠ σ⁻¹ i := fun heq => h2 (by rw [heq]; simp)
      rw [gmNeighbors_permEdges_cyc σ h1 h2, Finset.card_pair hne]
      simp [h1, h2]

private lemma gmCoverDegree_permEdges_eq_two {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    GobelMisraColoredGraph.coverDegree (gmPermEdges σ) i = 2 ↔ σ i ≠ i ∧ σ (σ i) ≠ i := by
  rw [gmCoverDegree_eq_card_neighbors]
  by_cases h1 : σ i = i
  · simp [gmNeighbors_permEdges_fix σ h1, h1]
  · by_cases h2 : σ (σ i) = i
    · simp [gmNeighbors_permEdges_invol σ h1 h2, h1, h2]
    · have hne : σ i ≠ σ⁻¹ i := fun heq => h2 (by rw [heq]; simp)
      rw [gmNeighbors_permEdges_cyc σ h1 h2, Finset.card_pair hne]
      simp [h1, h2]

private lemma gmCoverDegree_permEdges_le_two {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    GobelMisraColoredGraph.coverDegree (gmPermEdges σ) i ≤ 2 := by
  rw [gmCoverDegree_eq_card_neighbors]
  by_cases h1 : σ i = i
  · simp [gmNeighbors_permEdges_fix σ h1]
  · by_cases h2 : σ (σ i) = i
    · simp [gmNeighbors_permEdges_invol σ h1 h2]
    · have hne : σ i ≠ σ⁻¹ i := fun heq => h2 (by rw [heq]; simp)
      rw [gmNeighbors_permEdges_cyc σ h1 h2, Finset.card_pair hne]

private lemma gmIsRawCover_permEdges {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    gmIsRawCover (gmPermEdges σ) := by
  refine ⟨?_, gmCoverDegree_permEdges_le_two σ, ?_⟩
  · intro e he
    simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact he.1
  · intro e he
    simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [gmCoverDegree_permEdges_eq_one, gmCoverDegree_permEdges_eq_one]
    have hne : e.1 ≠ e.2 := ne_of_lt he.1
    rcases he.2 with h | h
    · constructor
      · rintro ⟨_, h2⟩
        rw [h] at h2
        exact ⟨h2 ▸ hne, by rw [h2, h]⟩
      · rintro ⟨_, h2⟩
        have h1 : σ e.2 = e.1 := σ.injective (by rw [h2, h])
        exact ⟨h ▸ hne.symm, by rw [h, h1]⟩
    · constructor
      · rintro ⟨_, h2⟩
        have h1 : σ e.1 = e.2 := σ.injective (by rw [h2, h])
        exact ⟨h ▸ hne, by rw [h, h1]⟩
      · rintro ⟨_, h2⟩
        rw [h] at h2
        exact ⟨h2 ▸ hne.symm, by rw [h2, h]⟩

private lemma gmIsCover_permEdges {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (σ : Equiv.Perm (Fin n))
    (hvalid : gmIsValidPerm G σ) :
    G.IsCover (gmPermEdges σ) := by
  have hraw := gmIsRawCover_permEdges σ
  refine ⟨?_, hraw.2.1, hraw.2.2⟩
  intro e he
  simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine ⟨he.1, ?_⟩
  rcases he.2 with h | h
  · rw [G.edgeColor_symm, ← h]
    exact hvalid e.1 (h ▸ ne_of_gt he.1)
  · rw [← h]
    exact hvalid e.2 (h ▸ ne_of_lt he.1)

private lemma gmIsValidPerm_of_isCover {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) {edges : Finset (Fin n × Fin n)}
    (hcov : G.IsCover edges) {σ : Equiv.Perm (Fin n)} (hσ : gmPermEdges σ = edges) :
    gmIsValidPerm G σ := by
  intro i hi
  have hadj : GobelMisraColoredGraph.coverAdj edges i (σ i) := by
    rw [← hσ, gmCoverAdj_permEdges]
    exact ⟨hi, Or.inl rfl⟩
  rcases hadj with hmem | hmem
  · rw [G.edgeColor_symm]
    exact (hcov.1 (i, σ i) hmem).2
  · exact (hcov.1 (σ i, i) hmem).2

private lemma gmProd_concentration_eq_zero_of_not_valid {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) {σ : Equiv.Perm (Fin n)}
    (hnv : ¬ gmIsValidPerm G σ) :
    (∏ i : Fin n, G.concentration (σ i) i) = 0 := by
  simp only [gmIsValidPerm, not_forall] at hnv
  rcases hnv with ⟨i, hi⟩
  push Not at hi
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [GobelMisraColoredGraph.concentration, ite_eq_right_iff]
  have h1 : σ i ≠ i := hi.1
  rw [if_neg h1]
  cases h : G.edgeColor (σ i) i with
  | none => rfl
  | some c => exfalso; exact hi.2 (by simp [h])

private lemma gmProd_X_eq_monomial {ι α : Type*} (s : Finset ι) (f : ι → α) :
    (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial α ℤ)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

private noncomputable def gmPermVar {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (σ : Equiv.Perm (Fin n))
    (hvalid : gmIsValidPerm G σ) (i : Fin n) : V ⊕ E :=
  if h : σ i = i then Sum.inl (G.vertexColor i)
  else Sum.inr ((G.edgeColor (σ i) i).get (hvalid i h))

private lemma gmConcentration_eq_X {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (σ : Equiv.Perm (Fin n))
    (hvalid : gmIsValidPerm G σ) (i : Fin n) :
    G.concentration (σ i) i = MvPolynomial.X (gmPermVar G σ hvalid i) := by
  unfold GobelMisraColoredGraph.concentration gmPermVar
  by_cases h : σ i = i
  · rw [if_pos h, dif_pos h, h]
  · rw [if_neg h, dif_neg h]
    rcases Option.isSome_iff_exists.mp (hvalid i h) with ⟨c, hc⟩
    simp [hc]

private lemma gmPermExp_eq_coverExponent {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (σ : Equiv.Perm (Fin n))
    (hvalid : gmIsValidPerm G σ) :
    ((∑ i : Fin n, Finsupp.single (gmPermVar G σ hvalid i) 1 : (V ⊕ E) →₀ ℕ) :
      (V ⊕ E) → ℕ) = G.coverExponent (gmPermEdges σ) := by
  classical
  funext x
  rw [Finsupp.coe_finset_sum, Finset.sum_apply]
  cases x with
  | inl v =>
    simp only [GobelMisraColoredGraph.coverExponent, Finsupp.single_apply]
    trans (Finset.univ.filter fun i : Fin n => gmPermVar G σ hvalid i = Sum.inl v).card
    · rw [Finset.card_filter]
    · congr 1
      ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, gmPermVar, gmCoverDegree_permEdges_eq_zero]
      by_cases h : σ i = i
      · simp [h]
      · simp [h]
  | inr c =>
    simp only [GobelMisraColoredGraph.coverExponent, Finsupp.single_apply]
    have hLHS :
        (∑ i : Fin n, if gmPermVar G σ hvalid i = Sum.inr c then (1 : ℕ) else 0) =
        (Finset.univ.filter fun i : Fin n => σ i ≠ i ∧ G.edgeColor (σ i) i = some c).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : σ i = i
      · simp [gmPermVar, h1]
      · have hiff : gmPermVar G σ hvalid i = Sum.inr c ↔ G.edgeColor (σ i) i = some c := by
          unfold gmPermVar
          rw [dif_neg h1]
          rcases Option.isSome_iff_exists.mp (hvalid i h1) with ⟨d, hd⟩
          simp [hd]
        simp [h1, hiff]
    rw [hLHS]
    let toEdge : Fin n → Fin n × Fin n := fun i =>
      if i < σ i then (i, σ i) else (σ i, i)
    have hmap : ∀ i ∈ Finset.univ.filter (fun i : Fin n => σ i ≠ i ∧ G.edgeColor (σ i) i = some c),
        toEdge i ∈ gmPermEdges σ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and, toEdge]
      split_ifs with hlt
      · exact ⟨hlt, Or.inl rfl⟩
      · exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hi.1, Or.inr rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hne : e.1 ≠ e.2 := ne_of_lt he.1
    by_cases hc : G.edgeColor e.1 e.2 = some c
    · rw [if_pos hc]
      have hfib :
          (Finset.univ.filter (fun i : Fin n => σ i ≠ i ∧ G.edgeColor (σ i) i = some c)).filter
            (fun i => toEdge i = e) =
          ({e.1, e.2} : Finset (Fin n)).filter (fun i =>
            (i = e.1 ∧ σ e.1 = e.2) ∨ (i = e.2 ∧ σ e.2 = e.1)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, toEdge]
        constructor
        · rintro ⟨⟨hi1, _⟩, hte⟩
          split_ifs at hte with hlt
          · have h1 : i = e.1 := congrArg Prod.fst hte
            have h2 : σ i = e.2 := congrArg Prod.snd hte
            exact ⟨Or.inl h1, Or.inl ⟨h1, h1 ▸ h2⟩⟩
          · have h1 : σ i = e.1 := congrArg Prod.fst hte
            have h2 : i = e.2 := congrArg Prod.snd hte
            exact ⟨Or.inr h2, Or.inr ⟨h2, h2 ▸ h1⟩⟩
        · rintro ⟨_, ⟨rfl, hσ⟩ | ⟨rfl, hσ⟩⟩
          · refine ⟨⟨hσ ▸ hne.symm, ?_⟩, ?_⟩
            · rw [hσ, G.edgeColor_symm]; exact hc
            · rw [if_pos (hσ ▸ he.1), hσ]
          · refine ⟨⟨hσ ▸ hne, ?_⟩, ?_⟩
            · rw [hσ]; exact hc
            · rw [if_neg (not_lt.mpr (le_of_lt (hσ ▸ he.1))), hσ]
      rw [hfib]
      by_cases hdeg : GobelMisraColoredGraph.coverDegree (gmPermEdges σ) e.1 = 1
      · rw [if_pos hdeg]
        rw [gmCoverDegree_permEdges_eq_one] at hdeg
        have h1 : σ e.1 = e.2 := by
          rcases he.2 with h | h
          · exact h
          · exact σ.injective (by rw [hdeg.2, h])
        have h2 : σ e.2 = e.1 := by rw [← h1, hdeg.2]
        have hsub : ({e.1, e.2} : Finset (Fin n)).filter
            (fun i => (i = e.1 ∧ σ e.1 = e.2) ∨ (i = e.2 ∧ σ e.2 = e.1)) = {e.1, e.2} := by
          ext i; simp [h1, h2]
        rw [hsub, Finset.card_pair hne]
      · rw [if_neg hdeg]
        rw [gmCoverDegree_permEdges_eq_one] at hdeg
        rcases he.2 with h1 | h2
        · have hnot2 : σ e.2 ≠ e.1 := fun h2 => hdeg ⟨h1 ▸ hne.symm, by rw [h1, h2]⟩
          have hsub : ({e.1, e.2} : Finset (Fin n)).filter
              (fun i => (i = e.1 ∧ σ e.1 = e.2) ∨ (i = e.2 ∧ σ e.2 = e.1)) = {e.1} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, h1, hnot2, and_true, and_false, or_false]; exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
          rw [hsub, Finset.card_singleton]
        · have hnot1 : σ e.1 ≠ e.2 := fun h1 => hdeg ⟨h1 ▸ hne.symm, by rw [h1, h2]⟩
          have hsub : ({e.1, e.2} : Finset (Fin n)).filter
              (fun i => (i = e.1 ∧ σ e.1 = e.2) ∨ (i = e.2 ∧ σ e.2 = e.1)) = {e.2} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, h2, hnot1, and_true, and_false, false_or]; exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
          rw [hsub, Finset.card_singleton]
    · rw [if_neg hc]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hte
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [toEdge] at hte
      split_ifs at hte with hlt
      · have h1 : i = e.1 := congrArg Prod.fst hte
        have h2 : σ i = e.2 := congrArg Prod.snd hte
        rw [h2, h1, G.edgeColor_symm] at hi
        exact hc hi.2
      · have h1 : σ i = e.1 := congrArg Prod.fst hte
        have h2 : i = e.2 := congrArg Prod.snd hte
        rw [h1, h2] at hi
        exact hc hi.2

open Classical in
private lemma gmCoeff_prod_concentration {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (σ : Equiv.Perm (Fin n))
    (hvalid : gmIsValidPerm G σ) (m : (V ⊕ E) →₀ ℕ) :
    (∏ i : Fin n, G.concentration (σ i) i).coeff m =
      if G.coverExponent (gmPermEdges σ) = (m : (V ⊕ E) → ℕ) then 1 else 0 := by
  have hprod : (∏ i : Fin n, G.concentration (σ i) i) =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (gmPermVar G σ hvalid i) 1) 1 := by
    rw [← gmProd_X_eq_monomial]
    exact Finset.prod_congr rfl fun i _ => gmConcentration_eq_X G σ hvalid i
  rw [hprod, MvPolynomial.coeff_monomial]
  have heq :
      ((∑ i : Fin n, Finsupp.single (gmPermVar G σ hvalid i) 1 : (V ⊕ E) →₀ ℕ) = m) ↔
      (G.coverExponent (gmPermEdges σ) = (m : (V ⊕ E) → ℕ)) := by
    rw [← DFunLike.coe_injective.eq_iff, gmPermExp_eq_coverExponent]
  by_cases h : G.coverExponent (gmPermEdges σ) = (m : (V ⊕ E) → ℕ)
  · rw [if_pos (heq.mpr h), if_pos h]
  · rw [if_neg (mt heq.mp h), if_neg h]

private lemma gmReflTransGen_permEdges_iff_sameCycle {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj (gmPermEdges σ)) i j ↔
      σ.SameCycle i j := by
  constructor
  · intro h
    induction h with
    | refl => exact Equiv.Perm.SameCycle.refl σ i
    | tail _ hab ih =>
      rw [gmCoverAdj_permEdges] at hab
      refine ih.trans ?_
      rcases hab.2 with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
  · rintro ⟨k, rfl⟩
    have hpos : ∀ (m : ℕ) (x : Fin n),
        Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj (gmPermEdges σ)) x ((σ ^ m) x) := by
      intro m
      induction m with
      | zero => intro x; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply]
        by_cases heq : σ ((σ ^ m) x) = (σ ^ m) x
        · rw [heq]; exact ih x
        · refine Relation.ReflTransGen.tail (ih x) ?_
          rw [gmCoverAdj_permEdges]
          exact ⟨heq, Or.inl rfl⟩
    have hneg : ∀ (m : ℕ) (x : Fin n),
        Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj (gmPermEdges σ)) x ((σ⁻¹ ^ m) x) := by
      intro m
      induction m with
      | zero => intro x; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply]
        by_cases heq : σ⁻¹ ((σ⁻¹ ^ m) x) = (σ⁻¹ ^ m) x
        · rw [heq]; exact ih x
        · refine Relation.ReflTransGen.tail (ih x) ?_
          rw [gmCoverAdj_permEdges]
          exact ⟨heq, Or.inr rfl⟩
    rcases k with m | m
    · exact hpos m i
    · have : (σ ^ Int.negSucc m) = σ⁻¹ ^ (m + 1) := by
        rw [zpow_negSucc, inv_pow]
      rw [this]
      exact hneg (m + 1) i

private lemma gmSign_eq_neg_one_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^ (n - (GobelMisraColoredGraph.componentRoots (gmPermEdges σ)).card) := by
  classical
  have hprod : σ = σ.cycleFactorsFinset.noncommProd id (Equiv.Perm.cycleFactorsFinset_mem_commute σ) :=
    (Equiv.Perm.cycleFactorsFinset_noncommProd σ).symm
  have hsign_prod :
      (Equiv.Perm.sign σ : ℤ) =
        ∏ c ∈ σ.cycleFactorsFinset, (Equiv.Perm.sign c : ℤ) := by
    have h2 : ∀ (S : Finset (Equiv.Perm (Fin n))) (hc : (S : Set (Equiv.Perm (Fin n))).Pairwise Commute),
        Equiv.Perm.sign (S.noncommProd id hc) = ∏ c ∈ S, Equiv.Perm.sign c := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.noncommProd_empty, map_one, Finset.prod_empty]
      | insert a s ha ih =>
        intro hc
        rw [Finset.noncommProd_insert_of_notMem s a id hc ha, map_mul, Finset.prod_insert ha, ih]
        rfl
    have h3 : Equiv.Perm.sign σ = ∏ c ∈ σ.cycleFactorsFinset, Equiv.Perm.sign c := by
      conv_lhs => rw [hprod]
      exact h2 _ _
    rw [h3]
    push_cast
    rfl
  have hsign_each : ∀ c ∈ σ.cycleFactorsFinset,
      (Equiv.Perm.sign c : ℤ) = (-1 : ℤ) ^ (c.support.card - 1) := by
    intro c hc
    have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hcard : 1 ≤ c.support.card := by
      have hne : c.support.Nonempty := by
        rcases hcyc with ⟨x, hx, _⟩
        exact ⟨x, Equiv.Perm.mem_support.mpr hx⟩
      exact Finset.one_le_card.mpr hne
    rw [hcyc.sign]
    have hpow : (-1 : ℤ) ^ c.support.card = (-1 : ℤ) * (-1 : ℤ) ^ (c.support.card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hcard, pow_succ']
    push_cast
    rw [hpow]
    ring
  rw [hsign_prod, Finset.prod_congr rfl hsign_each, Finset.prod_pow_eq_pow_sum]
  congr 1
  have hdisj : (σ.cycleFactorsFinset : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
      (fun c => c.support) := by
    intro c1 hc1 c2 hc2 hne
    exact Finset.disjoint_iff_ne.mpr fun x hx1 y hx2 hxy => by
      subst hxy
      have hd := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc1 hc2 hne
      rcases hd x with h1 | h2
      · exact Equiv.Perm.mem_support.mp hx1 h1
      · exact Equiv.Perm.mem_support.mp hx2 h2
  have hbiUnion : σ.cycleFactorsFinset.biUnion (fun c => c.support) = σ.support := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨c, hc, hx⟩
      exact Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx
    · intro hx
      refine ⟨σ.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx, ?_⟩
      exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl σ x, hx⟩
  have hsum_card : (∑ c ∈ σ.cycleFactorsFinset, c.support.card) = σ.support.card := by
    rw [← Finset.card_biUnion hdisj, hbiUnion]
  have hle1 : ∀ c ∈ σ.cycleFactorsFinset, 1 ≤ c.support.card := by
    intro c hc
    rcases (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1 with ⟨x, hx, _⟩
    exact Finset.one_le_card.mpr ⟨x, Equiv.Perm.mem_support.mpr hx⟩
  have hsum_sub :
      (∑ c ∈ σ.cycleFactorsFinset, (c.support.card - 1)) =
        σ.support.card - σ.cycleFactorsFinset.card := by
    have hadd : (∑ c ∈ σ.cycleFactorsFinset, (c.support.card - 1)) + σ.cycleFactorsFinset.card =
        σ.support.card := by
      rw [← hsum_card, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c hc => Nat.sub_add_cancel (hle1 c hc)
    omega
  rw [hsum_sub]
  let roots := GobelMisraColoredGraph.componentRoots (gmPermEdges σ)
  have hroots_non_supp : roots \ σ.support = Finset.univ \ σ.support := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, roots,
      GobelMisraColoredGraph.componentRoots, Finset.mem_filter,
      gmReflTransGen_permEdges_iff_sameCycle, Equiv.Perm.mem_support, not_not]
    constructor
    · exact fun ⟨_, hi⟩ => hi
    · intro hi
      refine ⟨fun j hj => ?_, hi⟩
      rcases hj with ⟨k, rfl⟩
      have hfix : (σ ^ k) i = i := by
        have h1 : ∀ m : ℕ, (σ ^ m) i = i := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hi]
        have h2 : σ⁻¹ i = i := (Equiv.symm_apply_eq σ).mpr hi.symm
        have h3 : ∀ m : ℕ, (σ⁻¹ ^ m) i = i := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h2]
        rcases k with m | m
        · exact h1 m
        · rw [zpow_negSucc, ← inv_pow]; exact h3 (m + 1)
      rw [hfix]
  have hroots_supp_card : (roots ∩ σ.support).card = σ.cycleFactorsFinset.card := by
    refine Finset.card_bij (fun i _ => σ.cycleOf i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_inter] at hi
      exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hi.2
    · intro i hi j hj hij
      simp only [Finset.mem_inter, roots, GobelMisraColoredGraph.componentRoots,
        Finset.mem_filter, Finset.mem_univ, true_and, gmReflTransGen_permEdges_iff_sameCycle] at hi hj
      have hsc : σ.SameCycle i j := by
        have hmem : j ∈ (σ.cycleOf i).support := by
          rw [hij]
          exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl σ j, hj.2⟩
        exact (Equiv.Perm.mem_support_cycleOf_iff.mp hmem).1
      exact le_antisymm (hi.1 j hsc) (hj.1 i hsc.symm)
    · intro c hc
      have hne : c.support.Nonempty := by
        rcases (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1 with ⟨x, hx, _⟩
        exact ⟨x, Equiv.Perm.mem_support.mpr hx⟩
      let r := c.support.min' hne
      have hr_mem : r ∈ c.support := Finset.min'_mem _ hne
      have hr_supp : r ∈ σ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc hr_mem
      have hcyc_eq : σ.cycleOf r = c := by
        have hmem := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hr_supp
        by_contra hne_c
        have hd := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hmem hc hne_c
        rcases hd r with h1 | h2
        · exact Equiv.Perm.mem_support.mp
            (Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl σ r, hr_supp⟩) h1
        · exact Equiv.Perm.mem_support.mp hr_mem h2
      refine ⟨r, ?_, hcyc_eq⟩
      simp only [Finset.mem_inter, roots, GobelMisraColoredGraph.componentRoots,
        Finset.mem_filter, Finset.mem_univ, true_and, gmReflTransGen_permEdges_iff_sameCycle]
      refine ⟨fun j hj => ?_, hr_supp⟩
      have hj_supp : j ∈ c.support := by
        rw [← hcyc_eq]
        exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨hj, hr_supp⟩
      exact Finset.min'_le _ _ hj_supp
  have hroots_split : roots.card = (roots ∩ σ.support).card + (roots \ σ.support).card :=
    (Finset.card_inter_add_card_sdiff roots σ.support).symm
  have hsdiff_card : (Finset.univ \ σ.support).card = n - σ.support.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hsupp_le : σ.support.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ σ.support
  have hcyc_le : σ.cycleFactorsFinset.card ≤ σ.support.card := by
    rw [← hsum_card, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hle1
  rw [hroots_split, hroots_supp_card, hroots_non_supp, hsdiff_card]
  omega

private noncomputable def gmCycleRoots {n : ℕ} (edges : Finset (Fin n × Fin n)) : Finset (Fin n) := by
  classical
  exact (GobelMisraColoredGraph.componentRoots edges).filter fun i =>
    GobelMisraColoredGraph.coverDegree edges i = 2

private lemma gmCoverDegree_eq_two_of_adj {n : ℕ} {edges : Finset (Fin n × Fin n)}
    (hraw : gmIsRawCover edges) {i j : Fin n}
    (hadj : GobelMisraColoredGraph.coverAdj edges i j)
    (hi : GobelMisraColoredGraph.coverDegree edges i = 2) :
    GobelMisraColoredGraph.coverDegree edges j = 2 := by
  have hj_le : GobelMisraColoredGraph.coverDegree edges j ≤ 2 := hraw.2.1 j
  have hj_pos : 0 < GobelMisraColoredGraph.coverDegree edges j := by
    rw [gmCoverDegree_eq_card_neighbors]
    refine Finset.card_pos.mpr ⟨i, ?_⟩
    classical
    simp [gmNeighbors, gmCoverAdj_symm hadj]
  have hj_ne1 : GobelMisraColoredGraph.coverDegree edges j ≠ 1 := by
    intro h1
    rcases hadj with hmem | hmem
    · have hi1 : GobelMisraColoredGraph.coverDegree edges i = 1 := (hraw.2.2 (i, j) hmem).mpr h1
      omega
    · have hi1 : GobelMisraColoredGraph.coverDegree edges i = 1 := (hraw.2.2 (j, i) hmem).mp h1
      omega
  omega

private lemma gmCoverDegree_eq_two_of_rtg {n : ℕ} {edges : Finset (Fin n × Fin n)}
    (hraw : gmIsRawCover edges) {i j : Fin n}
    (h : Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) i j)
    (hi : GobelMisraColoredGraph.coverDegree edges i = 2) :
    GobelMisraColoredGraph.coverDegree edges j = 2 := by
  induction h with
  | refl => exact hi
  | tail _ hab ih => exact gmCoverDegree_eq_two_of_adj hraw hab ih

private lemma gmRtg_symm {n : ℕ} {edges : Finset (Fin n × Fin n)} {i j : Fin n}
    (h : Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) i j) :
    Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact Relation.ReflTransGen.head (gmCoverAdj_symm hab) ih

private lemma gmFiber_card_zero {n : ℕ} (edges : Finset (Fin n × Fin n))
    (hraw : gmIsRawCover edges) (h0 : gmCycleRoots edges = ∅) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => gmPermEdges σ = edges).card = 1 := by
  classical
  have hdeg_le1 : ∀ i : Fin n, GobelMisraColoredGraph.coverDegree edges i ≤ 1 := by
    intro i
    by_contra hgt
    have hi2 : GobelMisraColoredGraph.coverDegree edges i = 2 := by
      have := hraw.2.1 i; omega
    let C := Finset.univ.filter (Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) i)
    have hCne : C.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Relation.ReflTransGen.refl⟩⟩
    let r := C.min' hCne
    have hrC : r ∈ C := Finset.min'_mem C hCne
    have hir : Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) i r := by
      simpa [C] using hrC
    have hr2 : GobelMisraColoredGraph.coverDegree edges r = 2 :=
      gmCoverDegree_eq_two_of_rtg hraw hir hi2
    have hr_root : r ∈ GobelMisraColoredGraph.componentRoots edges := by
      simp only [GobelMisraColoredGraph.componentRoots, Finset.mem_filter, Finset.mem_univ,
        true_and]
      intro j hj
      exact Finset.min'_le C j (by simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; exact hir.trans hj)
    have hr_cyc : r ∈ gmCycleRoots edges := by
      simp only [gmCycleRoots, Finset.mem_filter]; exact ⟨hr_root, hr2⟩
    rw [h0] at hr_cyc
    exact Finset.notMem_empty r hr_cyc
  let f : Fin n → Fin n := fun i =>
    if h : (gmNeighbors edges i).Nonempty then h.choose else i
  have hf_adj : ∀ i, (gmNeighbors edges i).Nonempty →
      GobelMisraColoredGraph.coverAdj edges i (f i) := by
    intro i hi
    simp only [f, dif_pos hi]
    have hm := hi.choose_spec
    simp only [gmNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  have hf_unique : ∀ i j, GobelMisraColoredGraph.coverAdj edges i j → j = f i := by
    intro i j hij
    have hi_ne : (gmNeighbors edges i).Nonempty := ⟨j, by simp [gmNeighbors, hij]⟩
    have hcard1 : (gmNeighbors edges i).card ≤ 1 := by
      rw [← gmCoverDegree_eq_card_neighbors]; exact hdeg_le1 i
    have hm1 : j ∈ gmNeighbors edges i := by simp [gmNeighbors, hij]
    have hm2 : f i ∈ gmNeighbors edges i := by simp [gmNeighbors, hf_adj i hi_ne]
    exact Finset.card_le_one.mp hcard1 j hm1 (f i) hm2
  have hf_invol : Function.Involutive f := by
    intro i
    by_cases hi : (gmNeighbors edges i).Nonempty
    · exact (hf_unique (f i) i (gmCoverAdj_symm (hf_adj i hi))).symm
    · simp [f, dif_neg hi]
  let σ₀ : Equiv.Perm (Fin n) := hf_invol.toPerm f
  have hσ₀_mem : gmPermEdges σ₀ = edges := by
    ext ⟨a, b⟩
    simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hab, h1 | h2⟩
      · have hne : (gmNeighbors edges a).Nonempty := by
          by_contra hempty
          have : σ₀ a = a := by simp [σ₀, f, dif_neg hempty]
          exact ne_of_lt hab (this.symm.trans h1)
        have hadj := hf_adj a hne
        change GobelMisraColoredGraph.coverAdj edges a (σ₀ a) at hadj
        rw [h1] at hadj
        rcases hadj with h | h
        · exact h
        · exact absurd (lt_trans hab (hraw.1 _ h)) (lt_irrefl a)
      · have hne : (gmNeighbors edges b).Nonempty := by
          by_contra hempty
          have : σ₀ b = b := by simp [σ₀, f, dif_neg hempty]
          exact ne_of_gt hab (this.symm.trans h2)
        have hadj := hf_adj b hne
        change GobelMisraColoredGraph.coverAdj edges b (σ₀ b) at hadj
        rw [h2] at hadj
        rcases hadj with h | h
        · exact absurd (lt_trans hab (hraw.1 _ h)) (lt_irrefl a)
        · exact h
    · intro hmem
      refine ⟨hraw.1 _ hmem, Or.inl ?_⟩
      exact (hf_unique a b (Or.inl hmem)).symm
  have huniq : ∀ σ : Equiv.Perm (Fin n), gmPermEdges σ = edges → σ = σ₀ := by
    intro σ hσ
    ext i
    by_cases hi : (gmNeighbors edges i).Nonempty
    · have hne : σ i ≠ i := by
        intro heq
        have h0' : GobelMisraColoredGraph.coverDegree edges i = 0 := by
          rw [← hσ, gmCoverDegree_permEdges_eq_zero]; exact heq
        rw [gmCoverDegree_eq_card_neighbors] at h0'
        exact hi.ne_empty (Finset.card_eq_zero.mp h0')
      have hadj : GobelMisraColoredGraph.coverAdj edges i (σ i) := by
        rw [← hσ, gmCoverAdj_permEdges]; exact ⟨hne, Or.inl rfl⟩
      exact congrArg Fin.val (hf_unique i (σ i) hadj)
    · have h0' : GobelMisraColoredGraph.coverDegree (gmPermEdges σ) i = 0 := by
        rw [hσ, gmCoverDegree_eq_card_neighbors,
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hi)]
      have hfix := (gmCoverDegree_permEdges_eq_zero σ i).mp h0'
      rw [hfix]
      simp [σ₀, f, dif_neg hi]
  have hset : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => gmPermEdges σ = edges) = {σ₀} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq σ, fun h => h ▸ hσ₀_mem⟩
  rw [hset, Finset.card_singleton]

private noncomputable def gmNextVert {n : ℕ} (edges : Finset (Fin n × Fin n))
    (prev cur : Fin n) : Fin n := by
  classical
  exact if h : ((gmNeighbors edges cur).erase prev).Nonempty then h.choose else cur

private lemma gmNextVert_spec {n : ℕ} {edges : Finset (Fin n × Fin n)}
    {prev cur : Fin n}
    (hdeg : GobelMisraColoredGraph.coverDegree edges cur = 2)
    (hadj : GobelMisraColoredGraph.coverAdj edges prev cur) :
    GobelMisraColoredGraph.coverAdj edges cur (gmNextVert edges prev cur) ∧
    gmNextVert edges prev cur ≠ prev := by
  classical
  have hpmem : prev ∈ gmNeighbors edges cur := by
    simp [gmNeighbors, gmCoverAdj_symm hadj]
  have hcard : ((gmNeighbors edges cur).erase prev).card = 1 := by
    rw [Finset.card_erase_of_mem hpmem, ← gmCoverDegree_eq_card_neighbors, hdeg]
  have hne : ((gmNeighbors edges cur).erase prev).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hspec := hne.choose_spec
  simp only [Finset.mem_erase, gmNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hspec
  simp only [gmNextVert, dif_pos hne]
  exact ⟨hspec.2, hspec.1⟩

private lemma gmNextVert_unique {n : ℕ} {edges : Finset (Fin n × Fin n)}
    {prev cur nxt : Fin n}
    (hdeg : GobelMisraColoredGraph.coverDegree edges cur = 2)
    (hadj1 : GobelMisraColoredGraph.coverAdj edges prev cur)
    (hadj2 : GobelMisraColoredGraph.coverAdj edges cur nxt)
    (hne : nxt ≠ prev) :
    nxt = gmNextVert edges prev cur := by
  classical
  have hpmem : prev ∈ gmNeighbors edges cur := by
    simp [gmNeighbors, gmCoverAdj_symm hadj1]
  have hcard : ((gmNeighbors edges cur).erase prev).card = 1 := by
    rw [Finset.card_erase_of_mem hpmem, ← gmCoverDegree_eq_card_neighbors, hdeg]
  have hne_s : ((gmNeighbors edges cur).erase prev).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hm1 : nxt ∈ (gmNeighbors edges cur).erase prev := by
    simp [Finset.mem_erase, gmNeighbors, hne, hadj2]
  have hm2 : gmNextVert edges prev cur ∈ (gmNeighbors edges cur).erase prev := by
    simp only [gmNextVert, dif_pos hne_s]
    exact hne_s.choose_spec
  exact Finset.card_le_one.mp (le_of_eq hcard) nxt hm1 (gmNextVert edges prev cur) hm2

private noncomputable def gmWalk {n : ℕ} (edges : Finset (Fin n × Fin n))
    (r u : Fin n) : ℕ → Fin n × Fin n
  | 0 => (r, u)
  | m + 1 =>
    let p := gmWalk edges r u m
    (p.2, gmNextVert edges p.1 p.2)

private lemma gmWalk_props {n : ℕ} {edges : Finset (Fin n × Fin n)}
    (hraw : gmIsRawCover edges) {r u : Fin n}
    (hr2 : GobelMisraColoredGraph.coverDegree edges r = 2)
    (hru : GobelMisraColoredGraph.coverAdj edges r u) :
    ∀ m : ℕ,
      Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) r (gmWalk edges r u m).1 ∧
      GobelMisraColoredGraph.coverAdj edges (gmWalk edges r u m).1 (gmWalk edges r u m).2 ∧
      GobelMisraColoredGraph.coverDegree edges (gmWalk edges r u m).1 = 2 ∧
      GobelMisraColoredGraph.coverDegree edges (gmWalk edges r u m).2 = 2 := by
  intro m
  induction m with
  | zero =>
    refine ⟨Relation.ReflTransGen.refl, hru, hr2, gmCoverDegree_eq_two_of_adj hraw hru hr2⟩
  | succ m ih =>
    rcases ih with ⟨hrtg, hadj, _, hd2⟩
    have hspec := gmNextVert_spec hd2 hadj
    refine ⟨Relation.ReflTransGen.tail hrtg hadj, hspec.1, hd2,
      gmCoverDegree_eq_two_of_adj hraw hspec.1 hd2⟩

open Classical in
private lemma gmExists_cycle_perm {n : ℕ} {edges : Finset (Fin n × Fin n)}
    (hraw : gmIsRawCover edges) {r u : Fin n}
    (hr2 : GobelMisraColoredGraph.coverDegree edges r = 2)
    (hru : GobelMisraColoredGraph.coverAdj edges r u) :
    ∃ cyc : Equiv.Perm (Fin n),
      cyc r = u ∧
      (∀ x : Fin n, ¬ Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) r x →
        cyc x = x) ∧
      gmPermEdges cyc = edges.filter (fun e =>
        Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) r e.1) := by
  let w := gmWalk edges r u
  let step : Fin n × Fin n → Fin n × Fin n := fun p => (p.2, gmNextVert edges p.1 p.2)
  have hw_step_sub : ∀ m, 1 ≤ m → w m = step (w (m - 1)) := by
    intro m hm
    cases m with
    | zero => omega
    | succ m' => rfl
  have hw_prop := gmWalk_props hraw hr2 hru
  have hstep_inj : ∀ a b,
      w a = w b → a > 0 → b > 0 → w (a - 1) = w (b - 1) := by
    intro a b hab ha hb
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    have h2 : (w a').2 = (w b').2 := congrArg Prod.fst hab
    have h3 : gmNextVert edges (w a').1 (w a').2 = gmNextVert edges (w b').1 (w b').2 :=
      congrArg Prod.snd hab
    have hadj_a := (hw_prop a').2.1
    have hadj_b := (hw_prop b').2.1
    have hd2_a := (hw_prop a').2.2.2
    have hspec_a := gmNextVert_spec hd2_a hadj_a
    have hspec_b := gmNextVert_spec (h2 ▸ hd2_a) hadj_b
    have h1 : (w a').1 = (w b').1 := by
      have ha_eq := gmNextVert_unique hd2_a (gmCoverAdj_symm hspec_a.1)
        (gmCoverAdj_symm hadj_a) hspec_a.2.symm
      have hb_eq := gmNextVert_unique hd2_a (gmCoverAdj_symm hspec_a.1)
        (gmCoverAdj_symm (h2 ▸ hadj_b)) (by rw [h3]; exact hspec_b.2.symm)
      exact ha_eq.trans hb_eq.symm
    exact Prod.ext h1 h2
  have hex_rep : ∃ L > 0, w L = w 0 := by
    obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite w
    wlog hlt : a < b generalizing a b
    · exact this b a hne.symm hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    clear hne
    induction a generalizing b with
    | zero => simpa using hab.symm
    | succ a ih =>
      have hb : 0 < b := lt_trans (Nat.succ_pos a) hlt
      have hprev := hstep_inj (a + 1) b hab (Nat.succ_pos a) hb
      have hlt' : a < b - 1 := by omega
      have hsub : b - (a + 1) = (b - 1) - a := by omega
      rw [hsub]
      exact ih (b - 1) hprev hlt'
  let L := Nat.find hex_rep
  have hL_spec : L > 0 ∧ w L = w 0 := Nat.find_spec hex_rep
  have hL_pos : 0 < L := hL_spec.1
  have hL_eq : w L = w 0 := hL_spec.2
  have hL_min : ∀ m, 0 < m → m < L → w m ≠ w 0 := fun m hm1 hm2 =>
    fun heq => Nat.find_min hex_rep hm2 ⟨hm1, heq⟩
  have hfst_inj : ∀ i j, i < L → j < L → (w i).1 = (w j).1 → i = j := by
    intro i j hi hj heq
    by_contra hne
    have hne' : i ≠ j := hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm hne'.symm hne'.symm (lt_of_le_of_ne (not_lt.mp hlt) hne'.symm)
    have hshift : ∀ a b, w a = w b → a < b → b < L → False := by
      intro a b hab h1 h2
      have hzero : w (b - a) = w 0 := by
        induction a generalizing b with
        | zero => simpa using hab.symm
        | succ a ih =>
          have hprev := hstep_inj (a + 1) b hab (Nat.succ_pos a) (by omega)
          have hsub : b - (a + 1) = (b - 1) - a := by omega
          rw [hsub]; exact ih (b - 1) hprev (by omega) (by omega)
      exact hL_min (b - a) (by omega) (by omega) hzero
    have hprev_i : ∃ p, GobelMisraColoredGraph.coverAdj edges p (w i).1 ∧
        gmNextVert edges p (w i).1 = (w i).2 := by
      cases i with
      | zero =>
        refine ⟨(w (L - 1)).1, ?_, ?_⟩
        · have hLm1 : w L = step (w (L - 1)) := hw_step_sub L hL_pos
          have h1 : (w 0).1 = (w (L - 1)).2 := by rw [← hL_eq, hLm1]
          rw [h1]; exact (hw_prop (L - 1)).2.1
        · have hLm1 : w L = step (w (L - 1)) := hw_step_sub L hL_pos
          have h1 : (w 0).1 = (w (L - 1)).2 := by rw [← hL_eq, hLm1]
          have h2 : (w 0).2 = gmNextVert edges (w (L - 1)).1 (w (L - 1)).2 := by
            rw [← hL_eq, hLm1]
          rw [h1]; exact h2.symm
      | succ i' =>
        exact ⟨(w i').1, (hw_prop i').2.1, rfl⟩
    rcases hprev_i with ⟨p, hp_adj, hp_next⟩
    have hj_adj : GobelMisraColoredGraph.coverAdj edges (w i).1 (w j).2 := by
      rw [heq]; exact (hw_prop j).2.1
    by_cases hjp : (w j).2 = p
    · have hrev : ∀ k, k ≤ j - i →
          (w (i + k)).1 = (w (j - k)).1 ∧
          (k < j - i → (w (i + k)).2 = (w (j - k - 1)).1) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨heq, fun hpos => ?_⟩
          have hstep_j : w j = step (w (j - 1)) := hw_step_sub j (by omega)
          have hjm1_eq : (w (j - 1)).2 = (w j).1 := (congrArg Prod.fst hstep_j).symm
          have hjm1_adj : GobelMisraColoredGraph.coverAdj edges (w (j - 1)).1 (w j).1 := by
            rw [← hjm1_eq]; exact (hw_prop (j - 1)).2.1
          have hjm1_next : gmNextVert edges (w (j - 1)).1 (w j).1 = (w j).2 := by
            rw [← hjm1_eq]; exact (congrArg Prod.snd hstep_j).symm
          have hspec_j := gmNextVert_spec (hw_prop j).2.2.1 hjm1_adj
          rw [hjm1_next, hjp] at hspec_j
          have := gmNextVert_unique (hw_prop i).2.2.1 hp_adj
            (heq ▸ gmCoverAdj_symm hjm1_adj) hspec_j.2.symm
          rw [hp_next] at this
          simpa using this.symm
        | succ k ih =>
          intro hk
          rcases ih (by omega) with ⟨h1, h2⟩
          have h2' := h2 (by omega)
          have h1_next : (w (i + (k + 1))).1 = (w (j - (k + 1))).1 := by
            have : i + (k + 1) = (i + k) + 1 := by omega
            rw [this]
            change (w (i + k)).2 = (w (j - (k + 1))).1
            have : j - (k + 1) = j - k - 1 := by omega
            rw [this]; exact h2'
          refine ⟨h1_next, fun hpos => ?_⟩
          have hsub : j - (k + 1) - 1 = j - k - 2 := by omega
          have hprev_eq : (w (j - k - 2)).2 = (w (j - k - 1)).1 := by
            have : j - k - 1 = (j - k - 2) + 1 := by omega
            rw [this]; rfl
          have hnext_eq : gmNextVert edges (w (j - k - 2)).1 (w (j - k - 1)).1 = (w (j - k)).1 := by
            have hstep1 : w (j - k - 1) = step (w (j - k - 2)) := by
              have : j - k - 1 = (j - k - 2) + 1 := by omega
              rw [this]; rfl
            have hstep2 : (w (j - k - 1)).2 = (w (j - k)).1 := by
              have : j - k = (j - k - 1) + 1 := by omega
              rw [this]; rfl
            rw [← hstep2, hstep1]
          have hne_prev : (w (j - k - 2)).1 ≠ (w (j - k)).1 := by
            have hadj := (hw_prop (j - k - 2)).2.1
            rw [hprev_eq] at hadj
            have hsp := gmNextVert_spec (hw_prop (j - k - 1)).2.2.1 hadj
            rw [hnext_eq] at hsp
            exact hsp.2.symm
          have hadj_a : GobelMisraColoredGraph.coverAdj edges (w (j - k - 1)).1 (w (j - k - 2)).1 := by
            have := (hw_prop (j - k - 2)).2.1
            rw [hprev_eq] at this
            exact gmCoverAdj_symm this
          have h_ik1_2 : (w (i + (k + 1))).2 = gmNextVert edges (w (i + k)).1 (w (i + k)).2 := rfl
          rw [h_ik1_2, h1, h2', hsub]
          have := gmNextVert_unique (hw_prop (j - k - 1)).2.2.1
            (by rw [← h1, ← h2']; exact (hw_prop (i + k)).2.1)
            hadj_a hne_prev
          exact this.symm
      let m := (j - i) / 2
      by_cases hpar : (j - i) % 2 = 0
      · have hprev := (hrev (m - 1) (by omega)).1
        have hstep_mid : (w (i + (m - 1) + 1)).2 = (w (j - (m - 1))).1 := by
          have : j - (m - 1) = (i + (m - 1) + 1) + 1 := by omega
          rw [this]; rfl
        have hspec_mid := gmNextVert_spec (hw_prop (i + (m - 1))).2.2.2 (hw_prop (i + (m - 1))).2.1
        change GobelMisraColoredGraph.coverAdj edges _ (w (i + (m - 1) + 1)).2 ∧
          (w (i + (m - 1) + 1)).2 ≠ (w (i + (m - 1))).1 at hspec_mid
        rw [hstep_mid, ← hprev] at hspec_mid
        exact hspec_mid.2 rfl
      · have h2 := (hrev m (by omega)).2 (by omega)
        have heq_mid : j - m - 1 = i + m := by omega
        rw [heq_mid] at h2
        exact gmCoverAdj_ne hraw.1 (hw_prop (i + m)).2.1 h2.symm
    · have h2eq : (w i).2 = (w j).2 := by
        rw [← hp_next]
        exact (gmNextVert_unique (hw_prop i).2.2.1 hp_adj hj_adj hjp).symm
      exact hshift i j (Prod.ext heq h2eq) hlt hj
  let S : Finset (Fin n) := (Finset.range L).image (fun i => (w i).1)
  have hS_closed : ∀ x ∈ S, ∀ y, GobelMisraColoredGraph.coverAdj edges x y → y ∈ S := by
    intro x hx y hxy
    simp only [S, Finset.mem_image, Finset.mem_range] at hx ⊢
    rcases hx with ⟨i, hiL, rfl⟩
    let nxtIdx := if i + 1 < L then i + 1 else 0
    let prvIdx := if 0 < i then i - 1 else L - 1
    have hnxt_eq : (w nxtIdx).1 = (w i).2 := by
      simp only [nxtIdx]
      split_ifs with hlt
      · rfl
      · have hi_eq : i + 1 = L := by omega
        have : (w L).1 = (w i).2 := by rw [← hi_eq]; rfl
        rw [← hL_eq]; exact this
    have hprv_adj : GobelMisraColoredGraph.coverAdj edges (w prvIdx).1 (w i).1 ∧
        gmNextVert edges (w prvIdx).1 (w i).1 = (w i).2 := by
      simp only [prvIdx]
      split_ifs with hpos
      · have hsi : w i = step (w (i - 1)) := hw_step_sub i hpos
        have h1 : (w (i - 1)).2 = (w i).1 := (congrArg Prod.fst hsi).symm
        have h2 : gmNextVert edges (w (i - 1)).1 (w (i - 1)).2 = (w i).2 := (congrArg Prod.snd hsi).symm
        rw [← h1]; exact ⟨(hw_prop (i - 1)).2.1, h2⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        have hLm1 : w L = step (w (L - 1)) := hw_step_sub L hL_pos
        have h1 : (w (L - 1)).2 = (w 0).1 := by rw [← hL_eq, hLm1]
        have h2 : gmNextVert edges (w (L - 1)).1 (w (L - 1)).2 = (w 0).2 := by
          rw [← hL_eq, hLm1]
        rw [← h1]; exact ⟨(hw_prop (L - 1)).2.1, h2⟩
    by_cases hyp : y = (w prvIdx).1
    · refine ⟨prvIdx, ?_, hyp.symm⟩
      simp only [prvIdx]; split_ifs <;> omega
    · have hyn : y = (w i).2 := by
        rw [← hprv_adj.2]
        exact gmNextVert_unique (hw_prop i).2.2.1 hprv_adj.1 hxy hyp
      refine ⟨nxtIdx, ?_, (hnxt_eq.trans hyn.symm)⟩
      simp only [nxtIdx]; split_ifs <;> omega
  have hS_eq_C : ∀ x : Fin n,
      x ∈ S ↔ Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) r x := by
    intro x
    constructor
    · intro hx
      simp only [S, Finset.mem_image, Finset.mem_range] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact (hw_prop i).1
    · intro hrtg
      induction hrtg with
      | refl => exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, rfl⟩
      | tail _ hab ih => exact hS_closed _ ih _ hab
  let f : Fin n → Fin n := fun x =>
    if h : ∃ i < L, (w i).1 = x then (w h.choose).2 else x
  have hf_w : ∀ i < L, f (w i).1 = (w i).2 := by
    intro i hi
    have hex : ∃ j < L, (w j).1 = (w i).1 := ⟨i, hi, rfl⟩
    simp only [f, dif_pos hex]
    have hch := hex.choose_spec
    have heq := hfst_inj hex.choose i hch.1 hi hch.2
    rw [heq]
  have hf_out : ∀ x, x ∉ S → f x = x := by
    intro x hx
    have hnex : ¬ ∃ i < L, (w i).1 = x := fun ⟨i, hi, h⟩ =>
      hx (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, h⟩)
    simp [f, dif_neg hnex]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ S
    · simp only [S, Finset.mem_image, Finset.mem_range] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [hf_w i hi] at hxy
      have hyS : y ∈ S := by
        by_contra hyn
        rw [hf_out y hyn] at hxy
        exact hyn (hS_closed _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩) _
          (hxy ▸ (hw_prop i).2.1))
      simp only [S, Finset.mem_image, Finset.mem_range] at hyS
      rcases hyS with ⟨j, hj, rfl⟩
      rw [hf_w j hj] at hxy
      let ni := if i + 1 < L then i + 1 else 0
      let nj := if j + 1 < L then j + 1 else 0
      have hni : (w ni).1 = (w i).2 := by
        simp only [ni]; split_ifs with h
        · rfl
        · have : i + 1 = L := by omega
          rw [← hL_eq, ← this]; rfl
      have hnj : (w nj).1 = (w j).2 := by
        simp only [nj]; split_ifs with h
        · rfl
        · have : j + 1 = L := by omega
          rw [← hL_eq, ← this]; rfl
      have hnij : ni = nj := hfst_inj ni nj (by simp only [ni]; split_ifs <;> omega)
        (by simp only [nj]; split_ifs <;> omega) (hni.trans (hxy.trans hnj.symm))
      have hij : i = j := by
        simp only [ni, nj] at hnij
        split_ifs at hnij <;> omega
      rw [hij]
    · rw [hf_out x hx] at hxy
      by_cases hy : y ∈ S
      · simp only [S, Finset.mem_image, Finset.mem_range] at hy
        rcases hy with ⟨j, hj, rfl⟩
        rw [hf_w j hj] at hxy
        exfalso
        exact hx (hS_closed _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩) _
          (hxy.symm ▸ (hw_prop j).2.1))
      · rw [hf_out y hy] at hxy; exact hxy
  let cyc : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨cyc, ?_, ?_, ?_⟩
  · change f r = u
    exact hf_w 0 hL_pos
  · intro x hx
    exact hf_out x (fun hm => hx ((hS_eq_C x).mp hm))
  · ext ⟨a, b⟩
    simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hab, h1 | h2⟩
      · have haS : a ∈ S := by
          by_contra han
          have : cyc a = a := hf_out a han
          exact ne_of_lt hab (this.symm.trans h1)
        simp only [S, Finset.mem_image, Finset.mem_range] at haS
        rcases haS with ⟨i, hi, rfl⟩
        have hb : (w i).2 = b := (hf_w i hi).symm.trans h1
        have hadj : GobelMisraColoredGraph.coverAdj edges (w i).1 b := hb ▸ (hw_prop i).2.1
        rcases hadj with h | h
        · exact ⟨h, (hw_prop i).1⟩
        · exact absurd (lt_trans hab (hraw.1 _ h)) (lt_irrefl _)
      · have hbS : b ∈ S := by
          by_contra hbn
          have : cyc b = b := hf_out b hbn
          exact ne_of_gt hab (this.symm.trans h2)
        simp only [S, Finset.mem_image, Finset.mem_range] at hbS
        rcases hbS with ⟨i, hi, rfl⟩
        have ha : (w i).2 = a := (hf_w i hi).symm.trans h2
        have hadj : GobelMisraColoredGraph.coverAdj edges (w i).1 a := ha ▸ (hw_prop i).2.1
        rcases hadj with h | h
        · exact absurd (lt_trans hab (hraw.1 ((w i).1, a) h)) (lt_irrefl _)
        · exact ⟨h, (hS_eq_C a).mp (hS_closed _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩) _ (Or.inr h))⟩
    · rintro ⟨hmem, hrtg⟩
      refine ⟨hraw.1 _ hmem, ?_⟩
      have haS : a ∈ S := (hS_eq_C a).mpr hrtg
      simp only [S, Finset.mem_image, Finset.mem_range] at haS
      rcases haS with ⟨i, hi, rfl⟩
      let prvIdx := if 0 < i then i - 1 else L - 1
      have hprv_lt : prvIdx < L := by simp only [prvIdx]; split_ifs <;> omega
      have hprv_spec : GobelMisraColoredGraph.coverAdj edges (w prvIdx).1 (w i).1 ∧
          (w prvIdx).2 = (w i).1 ∧
          gmNextVert edges (w prvIdx).1 (w i).1 = (w i).2 := by
        simp only [prvIdx]
        split_ifs with hpos
        · have hsi : w i = step (w (i - 1)) := hw_step_sub i hpos
          have h1 : (w (i - 1)).2 = (w i).1 := (congrArg Prod.fst hsi).symm
          have h2 : gmNextVert edges (w (i - 1)).1 (w (i - 1)).2 = (w i).2 := (congrArg Prod.snd hsi).symm
          exact ⟨h1 ▸ (hw_prop (i - 1)).2.1, h1, h1 ▸ h2⟩
        · have hi0 : i = 0 := by omega
          subst hi0
          have hLm1 : w L = step (w (L - 1)) := hw_step_sub L hL_pos
          have h1 : (w (L - 1)).2 = (w 0).1 := by rw [← hL_eq, hLm1]
          have h2 : gmNextVert edges (w (L - 1)).1 (w (L - 1)).2 = (w 0).2 := by
            rw [← hL_eq, hLm1]
          exact ⟨h1 ▸ (hw_prop (L - 1)).2.1, h1, h1 ▸ h2⟩
      by_cases hbp : b = (w prvIdx).1
      · right
        rw [hbp]
        change f (w prvIdx).1 = (w i).1
        rw [hf_w prvIdx hprv_lt, hprv_spec.2.1]
      · left
        change f (w i).1 = b
        rw [hf_w i hi, ← hprv_spec.2.2]
        exact (gmNextVert_unique (hw_prop i).2.2.1 hprv_spec.1 (Or.inl hmem) hbp).symm

private lemma gmAgree_on_comp {n : ℕ} {edges : Finset (Fin n × Fin n)}
    (hraw : gmIsRawCover edges) {r : Fin n}
    (hr2 : GobelMisraColoredGraph.coverDegree edges r = 2)
    {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h1 : gmPermEdges σ₁ = edges) (h2 : gmPermEdges σ₂ = edges)
    (hr_eq : σ₁ r = σ₂ r) :
    ∀ x : Fin n,
      Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) r x →
      σ₁ x = σ₂ x := by
  have hstep : ∀ x : Fin n,
      GobelMisraColoredGraph.coverDegree edges x = 2 →
      σ₁ x = σ₂ x →
      σ₁ (σ₁ x) = σ₂ (σ₂ x) := by
    intro x hx2 hxeq
    have hy2 : GobelMisraColoredGraph.coverDegree edges (σ₁ x) = 2 := by
      have hadj : GobelMisraColoredGraph.coverAdj edges x (σ₁ x) := by
        rw [← h1, gmCoverAdj_permEdges]
        have hne : σ₁ x ≠ x := by
          intro hfix
          have := (gmCoverDegree_permEdges_eq_zero σ₁ x).mpr hfix
          rw [h1] at this; omega
        exact ⟨hne, Or.inl rfl⟩
      exact gmCoverDegree_eq_two_of_adj hraw hadj hx2
    have h1_cyc := (gmCoverDegree_permEdges_eq_two σ₁ x).mp (h1.symm ▸ hx2)
    have h2_cyc := (gmCoverDegree_permEdges_eq_two σ₂ x).mp (h2.symm ▸ hx2)
    have h1y_cyc := (gmCoverDegree_permEdges_eq_two σ₁ (σ₁ x)).mp (h1.symm ▸ hy2)
    have h2y_cyc := (gmCoverDegree_permEdges_eq_two σ₂ (σ₂ x)).mp (h2.symm ▸ (hxeq ▸ hy2))
    have hadj_xy : GobelMisraColoredGraph.coverAdj edges x (σ₁ x) := by
      rw [← h1, gmCoverAdj_permEdges]; exact ⟨h1_cyc.1, Or.inl rfl⟩
    have hadj_1 : GobelMisraColoredGraph.coverAdj edges (σ₁ x) (σ₁ (σ₁ x)) := by
      rw [← h1, gmCoverAdj_permEdges]; exact ⟨h1y_cyc.1, Or.inl rfl⟩
    have hadj_2 : GobelMisraColoredGraph.coverAdj edges (σ₁ x) (σ₂ (σ₂ x)) := by
      rw [hxeq, ← h2, gmCoverAdj_permEdges]; exact ⟨h2y_cyc.1, Or.inl rfl⟩
    have eq1 := gmNextVert_unique hy2 hadj_xy hadj_1 h1_cyc.2
    have eq2 := gmNextVert_unique hy2 hadj_xy hadj_2 h2_cyc.2
    exact eq1.trans eq2.symm
  have hpow : ∀ m : ℕ, σ₁ ((σ₁ ^ m) r) = σ₂ ((σ₁ ^ m) r) := by
    intro m
    induction m with
    | zero => simpa using hr_eq
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hx2 : GobelMisraColoredGraph.coverDegree edges ((σ₁ ^ m) r) = 2 := by
        have hsc : σ₁.SameCycle r ((σ₁ ^ m) r) := ⟨m, rfl⟩
        have hrtg := (gmReflTransGen_permEdges_iff_sameCycle σ₁ r _).mpr hsc
        rw [h1] at hrtg
        exact gmCoverDegree_eq_two_of_rtg hraw hrtg hr2
      have hst := hstep ((σ₁ ^ m) r) hx2 ih
      rw [hst, ih]
  intro x hx
  rw [← h1, gmReflTransGen_permEdges_iff_sameCycle] at hx
  have hfin : ∃ m : ℕ, (σ₁ ^ m) r = x := by
    rcases hx with ⟨k, rfl⟩
    have hord : 0 < orderOf σ₁ := orderOf_pos σ₁
    let m := (k % (orderOf σ₁ : ℤ)).toNat
    refine ⟨m, ?_⟩
    have hmod : ((m : ℕ) : ℤ) = k % (orderOf σ₁ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
    have hpow_eq : (σ₁ ^ m : Equiv.Perm (Fin n)) = σ₁ ^ k := by
      rw [← zpow_natCast, hmod, zpow_mod_orderOf]
    rw [hpow_eq]
  rcases hfin with ⟨m, rfl⟩
  exact hpow m

private lemma gmFiber_card {n : ℕ} (k : ℕ) :
    ∀ edges : Finset (Fin n × Fin n),
      gmIsRawCover edges →
      (gmCycleRoots edges).card = k →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => gmPermEdges σ = edges).card = 2 ^ k := by
  classical
  induction k with
  | zero =>
    intro edges hraw hk
    exact gmFiber_card_zero edges hraw (Finset.card_eq_zero.mp hk)
  | succ k ih =>
    intro edges hraw hk
    have hne : (gmCycleRoots edges).Nonempty := Finset.card_pos.mp (by omega)
    let r := hne.choose
    have hr_cyc : r ∈ gmCycleRoots edges := hne.choose_spec
    have hr_root : r ∈ GobelMisraColoredGraph.componentRoots edges := by
      simp only [gmCycleRoots, Finset.mem_filter] at hr_cyc; exact hr_cyc.1
    have hr2 : GobelMisraColoredGraph.coverDegree edges r = 2 := by
      simp only [gmCycleRoots, Finset.mem_filter] at hr_cyc; exact hr_cyc.2
    have hnb_card : (gmNeighbors edges r).card = 2 := by
      rw [← gmCoverDegree_eq_card_neighbors]; exact hr2
    rcases Finset.card_eq_two.mp hnb_card with ⟨u, v, huv, hnb_eq⟩
    have hru : GobelMisraColoredGraph.coverAdj edges r u := by
      have : u ∈ gmNeighbors edges r := by rw [hnb_eq]; simp
      simpa [gmNeighbors] using this
    have hrv : GobelMisraColoredGraph.coverAdj edges r v := by
      have : v ∈ gmNeighbors edges r := by rw [hnb_eq]; simp
      simpa [gmNeighbors] using this
    rcases gmExists_cycle_perm hraw hr2 hru with ⟨cycU, hcycU_r, hcycU_out, hcycU_edges⟩
    rcases gmExists_cycle_perm hraw hr2 hrv with ⟨cycV, hcycV_r, hcycV_out, hcycV_edges⟩
    let inC : Fin n → Prop := Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) r
    let edgesC := edges.filter (fun e => inC e.1)
    let edges' := edges \ edgesC
    have he_iff : ∀ e ∈ edges, inC e.1 ↔ inC e.2 := fun e he =>
      ⟨fun h => Relation.ReflTransGen.tail h (Or.inl he),
       fun h => Relation.ReflTransGen.tail h (Or.inr he)⟩
    have hdeg_edges' : ∀ x : Fin n,
        GobelMisraColoredGraph.coverDegree edges' x =
          if inC x then 0 else GobelMisraColoredGraph.coverDegree edges x := by
      intro x
      simp only [gmCoverDegree_eq_card_neighbors]
      split_ifs with hx
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        simp only [gmNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
          GobelMisraColoredGraph.coverAdj, edges', edgesC, Finset.mem_sdiff] at hy
        rcases hy with ⟨hmem, hnot⟩ | ⟨hmem, hnot⟩
        · exact hnot ⟨hmem, hx⟩
        · exact hnot ⟨hmem, (he_iff (y, x) hmem).mpr hx⟩
      · congr 1
        ext y
        simp only [gmNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
          GobelMisraColoredGraph.coverAdj, edges', edgesC, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl ⟨h, fun ⟨_, hx'⟩ => hx hx'⟩
          · exact Or.inr ⟨h, fun ⟨_, hy'⟩ => hx ((he_iff (y, x) h).mp hy')⟩
    have hraw' : gmIsRawCover edges' := by
      refine ⟨fun e he => hraw.1 e (Finset.sdiff_subset he), ?_, ?_⟩
      · intro i
        rw [hdeg_edges' i]
        split_ifs
        · omega
        · exact hraw.2.1 i
      · intro e he
        have hmem : e ∈ edges := Finset.sdiff_subset he
        have hn1 : ¬ inC e.1 := fun h1 => (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨hmem, h1⟩)
        have hn2 : ¬ inC e.2 := fun h2 => hn1 ((he_iff e hmem).mpr h2)
        rw [hdeg_edges' e.1, hdeg_edges' e.2, if_neg hn1, if_neg hn2]
        exact hraw.2.2 e hmem
    have hcycRoots' : gmCycleRoots edges' = (gmCycleRoots edges).erase r := by
      ext i
      simp only [gmCycleRoots, GobelMisraColoredGraph.componentRoots, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have hrtg_outside : ∀ x y, ¬ inC x →
          (Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges') x y ↔
           Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) x y) := by
        intro x y hnx
        constructor
        · intro h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hab ih =>
            refine Relation.ReflTransGen.tail ih ?_
            rcases hab with hm | hm
            · exact Or.inl (Finset.sdiff_subset hm)
            · exact Or.inr (Finset.sdiff_subset hm)
        · intro h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail hxa hab ih =>
            have hna : ¬ inC _ := fun ha => hnx (ha.trans (gmRtg_symm hxa))
            refine Relation.ReflTransGen.tail ih ?_
            rcases hab with hm | hm
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨hm, fun hc => hna (Finset.mem_filter.mp hc).2⟩)
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨hm, fun hc =>
                hna ((he_iff _ hm).mp (Finset.mem_filter.mp hc).2)⟩)
      constructor
      · rintro ⟨hmin', hdeg'⟩
        have hni : ¬ inC i := by
          intro hi; rw [hdeg_edges' i, if_pos hi] at hdeg'; omega
        rw [hdeg_edges' i, if_neg hni] at hdeg'
        refine ⟨fun heq => hni (heq ▸ Relation.ReflTransGen.refl), ?_, hdeg'⟩
        intro j hj
        exact hmin' j ((hrtg_outside i j hni).mpr hj)
      · rintro ⟨hne_r, hmin, hdeg⟩
        have hni : ¬ inC i := by
          intro hi
          have hle1 : r ≤ i := by
            simp only [GobelMisraColoredGraph.componentRoots, Finset.mem_filter, Finset.mem_univ,
              true_and] at hr_root
            exact hr_root i hi
          have hle2 : i ≤ r := hmin r (gmRtg_symm hi)
          exact hne_r (le_antisymm hle2 hle1)
        refine ⟨fun j hj => hmin j ((hrtg_outside i j hni).mp hj), ?_⟩
        rw [hdeg_edges' i, if_neg hni]; exact hdeg
    have hk' : (gmCycleRoots edges').card = k := by
      rw [hcycRoots', Finset.card_erase_of_mem hr_cyc, hk]; omega
    have hdisj_edges : ∀ (cyc σ' : Equiv.Perm (Fin n)),
        gmPermEdges cyc = edgesC → gmPermEdges σ' = edges' →
        (∀ x, ¬ inC x → cyc x = x) →
        gmPermEdges (cyc * σ') = edges := by
      intro cyc σ' hce hse hcout
      have hs_inC : ∀ x, inC x → σ' x = x := by
        intro x hx
        rw [← gmCoverDegree_permEdges_eq_zero, hse, hdeg_edges' x, if_pos hx]
      ext ⟨a, b⟩
      simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hab, h1 | h2⟩
        · by_cases ha : inC a
          · rw [Equiv.Perm.mul_apply, hs_inC a ha] at h1
            have : (a, b) ∈ gmPermEdges cyc := by
              simp [gmPermEdges, hab, h1]
            rw [hce] at this
            exact (Finset.mem_filter.mp this).1
          · have hσa_out : ¬ inC (σ' a) := fun h => by
              have := hs_inC (σ' a) h
              exact ha (by rw [← σ'.injective this]; exact h)
            rw [Equiv.Perm.mul_apply, hcout (σ' a) hσa_out] at h1
            have : (a, b) ∈ gmPermEdges σ' := by
              simp [gmPermEdges, hab, h1]
            rw [hse] at this
            exact Finset.sdiff_subset this
        · by_cases hb : inC b
          · rw [Equiv.Perm.mul_apply, hs_inC b hb] at h2
            have : (a, b) ∈ gmPermEdges cyc := by
              simp [gmPermEdges, hab, h2]
            rw [hce] at this
            exact (Finset.mem_filter.mp this).1
          · have hσb_out : ¬ inC (σ' b) := fun h => by
              have := hs_inC (σ' b) h
              exact hb (by rw [← σ'.injective this]; exact h)
            rw [Equiv.Perm.mul_apply, hcout (σ' b) hσb_out] at h2
            have : (a, b) ∈ gmPermEdges σ' := by
              simp [gmPermEdges, hab, h2]
            rw [hse] at this
            exact Finset.sdiff_subset this
      · intro hmem
        refine ⟨hraw.1 _ hmem, ?_⟩
        by_cases ha : inC a
        · have hb : inC b := (he_iff (a, b) hmem).mp ha
          have hcm : (a, b) ∈ gmPermEdges cyc := by
            rw [hce]; exact Finset.mem_filter.mpr ⟨hmem, ha⟩
          simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hcm
          rcases hcm.2 with h1 | h2
          · exact Or.inl (by rw [Equiv.Perm.mul_apply, hs_inC a ha, h1])
          · exact Or.inr (by rw [Equiv.Perm.mul_apply, hs_inC b hb, h2])
        · have hb : ¬ inC b := fun h => ha ((he_iff (a, b) hmem).mpr h)
          have hsm : (a, b) ∈ gmPermEdges σ' := by
            rw [hse]; exact Finset.mem_sdiff.mpr ⟨hmem, fun hc => ha (Finset.mem_filter.mp hc).2⟩
          simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hsm
          rcases hsm.2 with h1 | h2
          · exact Or.inl (by rw [Equiv.Perm.mul_apply, h1, hcout b hb])
          · exact Or.inr (by rw [Equiv.Perm.mul_apply, h2, hcout a ha])
    let F' := Finset.univ.filter fun σ' : Equiv.Perm (Fin n) => gmPermEdges σ' = edges'
    let F := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => gmPermEdges σ = edges
    have hcard_eq : F.card = (Finset.univ ×ˢ F' : Finset (Bool × Equiv.Perm (Fin n))).card := by
      symm
      refine Finset.card_bij (fun p _ => (if p.1 then cycU else cycV) * p.2) ?_ ?_ ?_
      · intro ⟨b, σ'⟩ hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and, F', Finset.mem_filter] at hp
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        cases b
        · exact hdisj_edges cycV σ' hcycV_edges hp hcycV_out
        · exact hdisj_edges cycU σ' hcycU_edges hp hcycU_out
      · intro ⟨b1, σ1⟩ hp1 ⟨b2, σ2⟩ hp2 heq
        simp only [Finset.mem_product, Finset.mem_univ, true_and, F', Finset.mem_filter] at hp1 hp2
        have h1r : σ1 r = r := by
          rw [← gmCoverDegree_permEdges_eq_zero, hp1, hdeg_edges' r, if_pos Relation.ReflTransGen.refl]
        have h2r : σ2 r = r := by
          rw [← gmCoverDegree_permEdges_eq_zero, hp2, hdeg_edges' r, if_pos Relation.ReflTransGen.refl]
        have hbr : (if b1 then cycU else cycV) r = (if b2 then cycU else cycV) r := by
          have := congrArg (fun p : Equiv.Perm (Fin n) => p r) heq
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1r, h2r] at this
          exact this
        have hb : b1 = b2 := by
          cases b1 <;> cases b2
          · rfl
          · exfalso; simp [hcycU_r, hcycV_r] at hbr; exact huv hbr.symm
          · exfalso; simp [hcycU_r, hcycV_r] at hbr; exact huv hbr
          · rfl
        subst hb
        exact Prod.ext rfl (mul_left_cancel heq)
      · intro σ hσ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hσr_mem : σ r ∈ gmNeighbors edges r := by
          have hne_r : σ r ≠ r := by
            intro hfix
            have := (gmCoverDegree_permEdges_eq_zero σ r).mpr hfix
            rw [hσ] at this; omega
          simp only [gmNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hσ, gmCoverAdj_permEdges]; exact ⟨hne_r, Or.inl rfl⟩
        rw [hnb_eq, Finset.mem_insert, Finset.mem_singleton] at hσr_mem
        let b : Bool := decide (σ r = u)
        let cyc := if b then cycU else cycV
        have hcyc_r : cyc r = σ r := by
          rcases hσr_mem with hu | hv
          · simp [cyc, b, hu, hcycU_r]
          · have hnu : σ r ≠ u := hv ▸ huv.symm
            have hb : b = false := decide_eq_false hnu
            simp [cyc, hb, hcycV_r, hv]
        have hcyc_out : ∀ x, ¬ inC x → cyc x = x := by
          dsimp only [cyc]; split_ifs
          · exact hcycU_out
          · exact hcycV_out
        have hcyc_edges : gmPermEdges cyc = edgesC := by
          dsimp only [cyc]; split_ifs
          · exact hcycU_edges
          · exact hcycV_edges
        let σ' : Equiv.Perm (Fin n) := cyc⁻¹ * σ
        have hσ_eq_cyc : ∀ x, inC x → σ x = cyc x := by
          have hF'_ne : F'.Nonempty := Finset.card_pos.mp (by rw [ih edges' hraw' hk']; positivity)
          rcases hF'_ne with ⟨τ', hτ'⟩
          simp only [F', Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
          have hτ'_inC : ∀ x, inC x → τ' x = x := fun x hx => by
            rw [← gmCoverDegree_permEdges_eq_zero, hτ', hdeg_edges' x, if_pos hx]
          have hcomp : gmPermEdges (cyc * τ') = edges := hdisj_edges cyc τ' hcyc_edges hτ' hcyc_out
          have hagree := gmAgree_on_comp hraw hr2 hσ hcomp (by
            rw [Equiv.Perm.mul_apply, hτ'_inC r Relation.ReflTransGen.refl, hcyc_r])
          intro x hx
          rw [hagree x hx, Equiv.Perm.mul_apply, hτ'_inC x hx]
        have hσ'_inC : ∀ x, inC x → σ' x = x := fun x hx => by
          simp [σ', Equiv.Perm.mul_apply, hσ_eq_cyc x hx]
        have hσ'_out : ∀ x, ¬ inC x → σ' x = σ x := fun x hx => by
          have hσx_out : ¬ inC (σ x) := fun h => by
            by_cases hfix : σ x = x
            · exact hx (hfix ▸ h)
            · have hadj : GobelMisraColoredGraph.coverAdj edges x (σ x) := by
                rw [← hσ, gmCoverAdj_permEdges]; exact ⟨hfix, Or.inl rfl⟩
              exact hx (Relation.ReflTransGen.tail h (gmCoverAdj_symm hadj))
          have hinv_out : cyc⁻¹ (σ x) = σ x :=
            (Equiv.symm_apply_eq cyc).mpr (hcyc_out (σ x) hσx_out).symm
          exact hinv_out
        have hσ'_edges : gmPermEdges σ' = edges' := by
          ext ⟨x, y⟩
          simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and,
            edges', edgesC, Finset.mem_sdiff]
          constructor
          · rintro ⟨hxy, h1 | h2⟩
            · have hnx : ¬ inC x := fun hx =>
                ne_of_lt hxy ((hσ'_inC x hx).symm.trans h1)
              rw [hσ'_out x hnx] at h1
              have hmem : (x, y) ∈ edges := by
                rw [← hσ]; simp [gmPermEdges, hxy, h1]
              exact ⟨hmem, fun hc => hnx hc.2⟩
            · have hny : ¬ inC y := fun hy =>
                ne_of_gt hxy ((hσ'_inC y hy).symm.trans h2)
              rw [hσ'_out y hny] at h2
              have hmem : (x, y) ∈ edges := by
                rw [← hσ]; simp [gmPermEdges, hxy, h2]
              exact ⟨hmem, fun hc => hny ((he_iff (x, y) hmem).mp hc.2)⟩
          · rintro ⟨hmem, hnot⟩
            have hnx : ¬ inC x := fun hx => hnot ⟨hmem, hx⟩
            have hny : ¬ inC y := fun hy => hnx ((he_iff (x, y) hmem).mpr hy)
            have hsm : (x, y) ∈ gmPermEdges σ := by rwa [hσ]
            simp only [gmPermEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hsm
            refine ⟨hsm.1, ?_⟩
            rcases hsm.2 with h1 | h2
            · exact Or.inl (by rw [hσ'_out x hnx, h1])
            · exact Or.inr (by rw [hσ'_out y hny, h2])
        refine ⟨(b, σ'), ?_, by simp [σ', cyc]⟩
        simp only [Finset.mem_product, Finset.mem_univ, true_and, F', Finset.mem_filter]
        exact hσ'_edges
    rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_bool,
      ih edges' hraw' hk', pow_succ']

private lemma gmCoeff_det_eq_coverCount {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (m : (V ⊕ E) →₀ ℕ) :
    G.concentration.det.coeff m = G.coverCount m := by
  classical
  rw [Matrix.det_apply]
  have h1 :
      (∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, G.concentration (σ i) i).coeff m) =
      ∑ σ ∈ Finset.univ.filter (gmIsValidPerm G),
        (Equiv.Perm.sign σ : ℤ) *
          if G.coverExponent (gmPermEdges σ) = (m : (V ⊕ E) → ℕ) then 1 else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hv : gmIsValidPerm G σ
    · rw [if_pos hv, gmCoeff_prod_concentration G σ hv m]
    · rw [if_neg hv, gmProd_concentration_eq_zero_of_not_valid G hv]; simp
  have h1' :
      (∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ∏ i : Fin n, G.concentration (σ i) i).coeff m =
      ∑ σ ∈ Finset.univ.filter (gmIsValidPerm G),
        (Equiv.Perm.sign σ : ℤ) *
          if G.coverExponent (gmPermEdges σ) = (m : (V ⊕ E) → ℕ) then 1 else 0 := by
    rw [MvPolynomial.coeff_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def]
  let covers := (Finset.univ : Finset (Fin n × Fin n)).powerset.filter fun edges =>
    G.IsCover edges ∧ G.coverExponent edges = (m : (V ⊕ E) → ℕ)
  have hsum_restrict :
      (∑ σ ∈ Finset.univ.filter (gmIsValidPerm G),
        (Equiv.Perm.sign σ : ℤ) *
          if G.coverExponent (gmPermEdges σ) = (m : (V ⊕ E) → ℕ) then 1 else 0) =
      ∑ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
          gmIsValidPerm G σ ∧ G.coverExponent (gmPermEdges σ) = (m : (V ⊕ E) → ℕ)),
        (Equiv.Perm.sign σ : ℤ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hv : gmIsValidPerm G σ
    · by_cases he : G.coverExponent (gmPermEdges σ) = (m : (V ⊕ E) → ℕ)
      · simp [hv, he]
      · simp [hv, he]
    · simp [hv]
  have hmaps : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      gmIsValidPerm G σ ∧ G.coverExponent (gmPermEdges σ) = (m : (V ⊕ E) → ℕ)),
      gmPermEdges σ ∈ covers := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [covers, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨gmIsCover_permEdges G σ hσ.1, hσ.2⟩
  rw [h1', hsum_restrict, ← Finset.sum_fiberwise_of_maps_to hmaps]
  simp only [GobelMisraColoredGraph.coverCount]
  refine Finset.sum_congr rfl fun edges hedges => ?_
  simp only [covers, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hedges
  have hfib_eq :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        gmIsValidPerm G σ ∧ G.coverExponent (gmPermEdges σ) = (m : (V ⊕ E) → ℕ))).filter
        (fun σ => gmPermEdges σ = edges) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => gmPermEdges σ = edges) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨⟨gmIsValidPerm_of_isCover G hedges.1 h, h.symm ▸ hedges.2⟩, h⟩
  rw [hfib_eq]
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => gmPermEdges σ = edges),
      (Equiv.Perm.sign σ : ℤ) =
        (-1 : ℤ) ^ (n - (GobelMisraColoredGraph.componentRoots edges).card) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [gmSign_eq_neg_one_pow σ, hσ]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hraw : gmIsRawCover edges := ⟨fun e he => (hedges.1.1 e he).1, hedges.1.2.1, hedges.1.2.2⟩
  rw [gmFiber_card (gmCycleRoots edges).card edges hraw rfl]
  push_cast
  rfl

private lemma gmCoverExponent_finite_support {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (edges : Finset (Fin n × Fin n)) :
    (Function.support (G.coverExponent edges)).Finite := by
  classical
  let sV : Finset (V ⊕ E) := Finset.univ.image (fun i : Fin n => Sum.inl (G.vertexColor i))
  let sE : Finset (V ⊕ E) := edges.biUnion fun e =>
    match G.edgeColor e.1 e.2 with
    | none => ∅
    | some c => {Sum.inr c}
  refine (sV ∪ sE).finite_toSet.subset ?_
  intro x hx
  simp only [Function.mem_support, ne_eq, GobelMisraColoredGraph.coverExponent] at hx
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, sV, sE, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_biUnion]
  cases x with
  | inl v =>
    left
    have hpos : (Finset.univ.filter fun i : Fin n =>
        GobelMisraColoredGraph.coverDegree edges i = 0 ∧ G.vertexColor i = v).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hx)
    rcases hpos with ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, congrArg Sum.inl hi.2⟩
  | inr c =>
    right
    obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    refine ⟨e, he, ?_⟩
    by_cases hc : G.edgeColor e.1 e.2 = some c
    · simp [hc]
    · simp [hc] at hne

private lemma gmCoverCount_eq_zero_of_infinite {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (exponent : (V ⊕ E) → ℕ)
    (hinf : ¬ (Function.support exponent).Finite) :
    G.coverCount exponent = 0 := by
  classical
  simp only [GobelMisraColoredGraph.coverCount]
  refine Finset.sum_eq_zero fun edges hedges => ?_
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hedges
  exfalso
  exact hinf (hedges.2 ▸ gmCoverExponent_finite_support G edges)

theorem wishpool_solution : wishpool_target_prop := by
  intro V E n₁ n₂ G₁ G₂
  rw [MvPolynomial.ext_iff]
  constructor
  · intro hdet exponent
    by_cases hfin : (Function.support exponent).Finite
    · let m : (V ⊕ E) →₀ ℕ := Finsupp.ofSupportFinite exponent hfin
      have hm : (m : (V ⊕ E) → ℕ) = exponent := rfl
      rw [← hm, ← gmCoeff_det_eq_coverCount G₁ m, ← gmCoeff_det_eq_coverCount G₂ m]
      exact hdet m
    · rw [gmCoverCount_eq_zero_of_infinite G₁ exponent hfin,
          gmCoverCount_eq_zero_of_infinite G₂ exponent hfin]
  · intro hcov m
    rw [gmCoeff_det_eq_coverCount G₁ m, gmCoeff_det_eq_coverCount G₂ m]
    exact hcov m
