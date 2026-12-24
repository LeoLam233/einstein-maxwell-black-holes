import GEODESIC_ACTUAL_SHORTCUT_R3
open Set Function Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- Retain an entire smaller physical segment of a varied null leg in
one actual open return patch, and retain the two side signs separately. -/
theorem other_end_actual_variation_crosses_same_patch_for_all_small_parameters
    (x v a : ℝ → SpaceTimeModel) (F D : ℝ → ℝ → SpaceTimeModel)
    (h : SecondFamily x v a F D) (O : Set SpaceTimeModel) (hO : IsOpen O)
    (q : SpaceTimeModel → ℝ) (hq : Continuous q)
    (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r)
    (hPat : ∀ t ∈ Icc l r, x t ∈ O)
    (hLeft : q (x l) < 0) (hRight : 0 < q (x r)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (∀ t ∈ Icc l r, F e t ∈ O) ∧
      q (F e l) < 0 ∧ 0 < q (F e r) := by
  have hIncl : Icc l r ⊆ Icc (0:ℝ) 1 := fun _ ht => ⟨hl.trans ht.1,ht.2.trans hr⟩
  have hProd (t : ℝ) (ht : t ∈ Icc l r) : ∀ᶠ p in jointFilter t, F p.1 p.2 ∈ O := by
    have hV := (h.joint t (hIncl ht)).1.varied
    rw [h.val t] at hV
    exact hV.eventually_mem (hO.mem_nhds (hPat t ht))
  choose A hA U hU hSub using fun t ht => Filter.mem_prod_iff.mp (hProd t ht)
  have hU' (t : Icc l r) : U t.val t.property ∈ 𝓝[Icc l r] t.val :=
    nhdsWithin_mono _ hIncl (hU t.val t.property)
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_nhdsWithin_subcover' U
    (fun t ht => hU' ⟨t,ht⟩)
  have hAll : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i : T, e ∈ A i.val.val i.val.property :=
    eventually_all.mpr (fun i => hA i.val.val i.val.property)
  have hFixed (t : ℝ) (ht : t ∈ Icc l r) : Tendsto (fun e => F e t) (𝓝[>] (0:ℝ)) (𝓝 (x t)) := by
    have hV := (h.joint t (hIncl ht)).1.varied
    rw [h.val t] at hV
    intro V hVn
    obtain ⟨A',hA',U',hU',hSub'⟩ := Filter.mem_prod_iff.mp (hV hVn)
    have htU : t ∈ U' := mem_of_mem_nhdsWithin (hIncl ht) hU'
    have hGood : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ A' := hA'
    exact hGood.mono fun e he => hSub' (show (e,t) ∈ A' ×ˢ U' from ⟨he,htU⟩)
  have hL := (hq.continuousAt.tendsto.comp (hFixed l ⟨le_rfl,hlr⟩)).eventually (Iio_mem_nhds hLeft)
  have hR := (hq.continuousAt.tendsto.comp (hFixed r ⟨hlr,le_rfl⟩)).eventually (Ioi_mem_nhds hRight)
  filter_upwards [hAll,hL,hR] with e he hle hre
  refine ⟨?_,hle,hre⟩
  intro t ht
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp (hT ht)
  obtain ⟨huT,htu⟩ := Set.mem_iUnion.mp hu
  exact hSub u u.property (show (e,t) ∈ A u u.property ×ˢ U u u.property from
    ⟨he ⟨u,huT⟩,htu⟩)

end
end EMClassification
#print axioms EMClassification.other_end_actual_variation_crosses_same_patch_for_all_small_parameters

