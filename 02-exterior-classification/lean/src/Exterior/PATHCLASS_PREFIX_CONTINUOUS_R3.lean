import DOC_PATHCLASS_PREFIX_ONE_SHEET
import DOC_ACTUAL_PATHCLASS_COVER_SHEET_HOMEOMORPH_R2
open Set Filter
open scoped Topology
namespace EMClassification
variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpaceTimeModel X]

theorem actualPathClassPrefix_continuous
    (x0 x z : X) (a : Path.Homotopic.Quotient x0 x) (p : Path x z) :
    @Continuous unitInterval (actualPathClassCover x0) inferInstance
      (actualPathCoverTopology x0) (fun t : unitInterval => (⟨p t,a.trans (Path.Homotopic.Quotient.mk
      (actualPathPrefix p t))⟩ : actualPathClassCover x0)) := by
  classical
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let f (t : unitInterval) : actualPathClassCover x0 :=
    ⟨p t,a.trans (Path.Homotopic.Quotient.mk (actualPathPrefix p t))⟩
  change Continuous f
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨U,b,hW⟩ := actualPathClassPrefix_eventually_oneSheet x0 x z a p t
  let W := actualPathClassSheet x0 U.center.val U.site U.classLeg b
  change ∀ᶠ s in 𝓝 t, f s ∈ W at hW
  let D := p ⁻¹' U.site
  have hpW (s : unitInterval) (hs : f s ∈ W) : s ∈ D := by
    obtain ⟨q,hq⟩ := hs
    have hq' : q.val = p s := congrArg (actualPathClassProjection x0) hq
    change p s ∈ U.site
    exact hq' ▸ q.property
  have ht : t ∈ D := hpW t hW.self_of_nhds
  let e := actualPathCoverSheet_homeomorph x0 U b
  let g (s : unitInterval) : actualPathClassCover x0 :=
    if hs : s ∈ D then (e.symm ⟨p s,hs⟩).val else f t
  have hgc : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : Continuous (fun s : D => (⟨p s.val,s.property⟩ : U.site)) :=
      (p.continuous.comp continuous_subtype_val).subtype_mk _
    have h := continuous_subtype_val.comp (e.symm.continuous.comp hsub)
    convert h using 1
    funext s
    change g s.val = _
    simp only [g,dite_eq_left s.property,Function.comp_apply]
  have heq : f =ᶠ[𝓝 t] g := by
    filter_upwards [hW] with s hs
    have hd := hpW s hs
    change f s = if hd : s ∈ D then (e.symm ⟨p s,hd⟩).val else f t
    rw [dite_eq_left hd]
    exact (congrArg Subtype.val (e.symm_apply_apply (⟨f s,hs⟩ : W))).symm
  exact ((hgc t ht).continuousAt ((U.isOpen_site.preimage p.continuous).mem_nhds ht)).congr heq.symm

end EMClassification
#print axioms EMClassification.actualPathClassPrefix_continuous
