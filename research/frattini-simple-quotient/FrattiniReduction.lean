import Target
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn

namespace KourovkaLocallyFiniteProper

theorem finiteIndex_eq_top_of_locallyFiniteProper
    {G : Type*} [Group G] [Infinite G] [Group.FG G]
    (proper : locallyFiniteSubgroups G) (H : Subgroup G) [H.FiniteIndex] :
    H = ⊤ := by
  by_contra h
  have : Group.FG H := inferInstance
  obtain ⟨S, hTop, hFinite⟩ := Group.fg_iff.mp (show Group.FG H from inferInstance)
  have generatedFinite := proper H h S hFinite
  rw [hTop] at generatedFinite
  have : Finite H :=
    Finite.of_injective (Subgroup.topEquiv (G := H)).symm
      (Subgroup.topEquiv (G := H)).symm.injective
  have cardG : Nat.card G ≠ 0 := by
    rw [← H.card_mul_index]
    exact Nat.mul_ne_zero Nat.card_pos.ne' Subgroup.FiniteIndex.index_ne_zero
  exact cardG (Nat.card_eq_zero_of_infinite)

theorem finiteImage_trivial_of_locallyFiniteProper
    {G F : Type*} [Group G] [Group F] [Infinite G] [Group.FG G] [Finite F]
    (proper : locallyFiniteSubgroups G) (f : G →* F) : f = 1 := by
  have : f.ker.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by
    rw [Subgroup.index_ker]
    exact Nat.card_pos.ne')
  exact MonoidHom.ker_eq_top_iff.mp (finiteIndex_eq_top_of_locallyFiniteProper proper f.ker)

private theorem finite_of_fg_image_of_locallyFinite {G Q : Type*} [Group G] [Group Q]
    [Group.FG Q] (f : G →* Q) (onto : Function.Surjective f)
    (localG : ∀ S : Set G, S.Finite → Finite (Subgroup.closure S)) : Finite Q := by
  classical
  obtain ⟨S, topS, finiteS⟩ := Group.fg_iff.mp (inferInstance : Group.FG Q)
  let lift := Function.surjInv onto
  let T := lift '' S
  have finiteClosure := localG T (finiteS.image lift)
  have imageT : f '' T = S := by
    change f '' (lift '' S) = S
    rw [Set.image_image]
    have comp : (fun x => f (lift x)) = id :=
      funext (Function.rightInverse_surjInv onto)
    rw [comp, Set.image_id]
  have mapTop : (Subgroup.closure T).map f = ⊤ := by
    rw [MonoidHom.map_closure, imageT, topS]
  have finiteTop : Finite (⊤ : Subgroup Q) := mapTop ▸ Finite.of_surjective _
    (f.subgroupMap_surjective (Subgroup.closure T))
  exact Finite.of_surjective (Subgroup.topEquiv (G := Q)) (Subgroup.topEquiv (G := Q)).surjective

theorem proper_normal_le_frattini
    {G : Type*} [Group G] [Infinite G] [Group.FG G]
    (proper : locallyFiniteSubgroups G) (N : Subgroup G) [N.Normal] (properN : N ≠ ⊤) :
    N ≤ frattini G := by
  unfold frattini Order.radical
  refine le_iInf fun H => le_iInf fun maximal => ?_
  by_contra h
  have hs : H ⊔ N = ⊤ := maximal.2 (H ⊔ N) (lt_of_le_of_ne le_sup_left (fun eq =>
    h (by
      have le : N ≤ H ⊔ N := le_sup_right
      rwa [← eq] at le)))
  let q := QuotientGroup.mk' N
  have mapN : N.map q = ⊥ := by
    apply (Subgroup.map_eq_bot_iff (f := q) N).mpr
    exact le_of_eq (QuotientGroup.ker_mk' N).symm
  have mapH : H.map q = ⊤ := by
    have eq := congrArg (Subgroup.map q) hs
    rwa [Subgroup.map_sup, mapN, sup_bot_eq, Subgroup.map_top_of_surjective q
      (QuotientGroup.mk'_surjective N)] at eq
  have onto : Function.Surjective (q.comp H.subtype) := by
    intro x
    have hx : x ∈ H.map q := mapH.symm ▸ Subgroup.mem_top x
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨⟨g, hg⟩, rfl⟩
  have : Finite (G ⧸ N) := finite_of_fg_image_of_locallyFinite
    (q.comp H.subtype) onto (proper H maximal.1)
  have trivial := finiteImage_trivial_of_locallyFiniteProper proper q
  exact properN ((QuotientGroup.ker_mk' N).symm.trans (MonoidHom.ker_eq_top_iff.mpr trivial))

open Subgroup in
private theorem exists_maximal_proper_subgroup {G : Type*} [Group G] [Group.FG G]
    [Nontrivial G] :
    ∃ N : Subgroup G, IsCoatom N := by
  let properSubgroups : Set (Subgroup G) := {H | H ≠ ⊤}
  have upper (c : Set (Subgroup G)) (sub : c ⊆ properSubgroups)
      (chain : IsChain (· ≤ ·) c) (M : Subgroup G) (hM : M ∈ c) :
      ∃ ub ∈ properSubgroups, ∀ H ∈ c, H ≤ ub := by
    have nonempty : c.Nonempty := ⟨M, hM⟩
    have hDir := chain.directedOn
    refine ⟨sSup c, ?_,
      fun _ hH => le_sSup hH⟩
    intro top
    obtain ⟨S, gen, finite⟩ := Group.fg_iff.mp (show Group.FG G from inferInstance)
    let sets : Set (Set G) := (fun H : Subgroup G => (H : Set G)) '' c
    have neSets : sets.Nonempty := nonempty.image _
    have directedSets : DirectedOn (· ⊆ ·) sets := by
      rintro _ ⟨H, hH, rfl⟩ _ ⟨K, hK, rfl⟩
      obtain ⟨L, hL, hHL, hKL⟩ := hDir H hH K hK
      exact ⟨L, ⟨L, hL, rfl⟩, hHL, hKL⟩
    have cover : S ⊆ ⋃₀ sets := by
      intro x _
      have hm : x ∈ sSup c := top.symm ▸ mem_top x
      obtain ⟨H, hH, hxH⟩ := (mem_sSup_of_directedOn nonempty hDir).mp hm
      exact Set.mem_sUnion.mpr ⟨H, ⟨H, hH, rfl⟩, hxH⟩
    obtain ⟨_, ⟨H, hH, rfl⟩, hSub⟩ :=
      directedSets.exists_mem_subset_of_finite_of_subset_sUnion neSets finite cover
    have hTop : H = ⊤ := top_unique (gen ▸ (closure_le H).mpr hSub)
    exact (sub hH) hTop
  obtain ⟨N, _, hN⟩ := zorn_le_nonempty₀ properSubgroups upper ⊥ bot_ne_top
  refine ⟨N, hN.1, fun K hNK => ?_⟩
  by_contra hK
  exact (not_le_of_gt hNK) (hN.2 hK hNK.le)

theorem frattini_is_greatest_proper_normal
    {G : Type*} [Group G] [Infinite G] [Group.FG G]
    (proper : locallyFiniteSubgroups G) :
    (frattini G).Normal ∧ frattini G ≠ ⊤ ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ frattini G := by
  obtain ⟨H, maximal⟩ := exists_maximal_proper_subgroup (G := G)
  refine ⟨inferInstance, ?_, fun N _ hN => proper_normal_le_frattini proper N hN⟩
  intro top
  exact maximal.1 (top_unique (top ▸ frattini_le_coatom maximal))

theorem frattini_quotient_infinite_simple
    {G : Type*} [Group G] [Infinite G] [Group.FG G]
    (proper : locallyFiniteSubgroups G) :
    Infinite (G ⧸ frattini G) ∧ IsSimpleGroup (G ⧸ frattini G) := by
  let N := frattini G
  obtain ⟨_, properN, greatest⟩ := frattini_is_greatest_proper_normal proper
  let q := QuotientGroup.mk' N
  have hInfinite : Infinite (G ⧸ N) := by
    apply not_finite_iff_infinite.mp
    intro h
    have trivial := finiteImage_trivial_of_locallyFiniteProper proper q
    exact properN ((QuotientGroup.ker_mk' N).symm.trans
      (MonoidHom.ker_eq_top_iff.mpr trivial))
  refine ⟨hInfinite, { eq_bot_or_eq_top_of_normal := ?_ }⟩
  intro K normal
  by_cases topK : K = ⊤
  · exact Or.inr topK
  · apply Or.inl
    have onto := QuotientGroup.mk'_surjective N
    have properPreimage : K.comap q ≠ ⊤ := fun h => topK
      (Subgroup.comap_injective onto (h.trans (Subgroup.comap_top q).symm))
    have ker : q.ker = N := QuotientGroup.ker_mk' N
    have preimageEq : K.comap q = N :=
      le_antisymm (greatest _ (normal.comap q) properPreimage)
        ((le_of_eq ker.symm).trans (q.ker_le_comap K))
    apply Subgroup.comap_injective onto
    exact preimageEq.trans ker.symm

end KourovkaLocallyFiniteProper

#print axioms KourovkaLocallyFiniteProper.proper_normal_le_frattini
#print axioms KourovkaLocallyFiniteProper.frattini_quotient_infinite_simple
