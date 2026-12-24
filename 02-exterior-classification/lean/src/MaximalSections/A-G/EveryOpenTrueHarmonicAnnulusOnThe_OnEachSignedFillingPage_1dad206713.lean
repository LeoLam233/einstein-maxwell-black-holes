import TOD4_GRAPH_ACTUAL_DOUBLE_INTERIOR_CHART_R2
import C30RTod5TheSameActuallySolvedOldGraphHasOneNonpositiveUnweightedCartesianTestOnItsTwoTrueEqualOuterAnnuliR4

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {Q:Type*}[TopologicalSpace Q]

/-- Restrict the original harmonic coordinates to a genuine open
annulus on one physical retained page. The inverse point is the
original harmonic inverse lifted into that very physical double,
not a new extremal graph atlas or an attachment across the join. -/
theorem c30rTod5_each_actual_open_cartesian_annulus_of_the_retained_base_has_both_real_page_charts_with_the_same_original_harmonic_read
    {K:Set Q}(k:OpenPartialHomeomorph Q SpaceModel)
    (d:K→ℝ)(dc:Continuous d)(dn:∀x,0≤d x)(x₀:K)
    (U:Set Q)(Uo:IsOpen U)(uk:U⊆k.source)(uK:U⊆K)
    (dp:∀q:K,q.val∈U→0<d q):
    ∃e:Bool→OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel,
      (∀ b x,x∈(e b).source ↔ x.val.2.val∈U ∧ actualFillingDoubleOpenSide d b x) ∧
      (∀b,(e b).target=k '' U) ∧
      (∀b (x:ActualFillingDouble d),e b x=k x.val.2.val) ∧
      (∀b y,y∈k '' U→((e b).symm y).val.2.val=k.symm y) ∧
      ∀b (q:K),q.val∈U→actualFillingDoubleIncl d b q∈(e b).source ∧
        e b (actualFillingDoubleIncl d b q)=k q.val:=by
  classical
  let V:Set SpaceModel:=k '' U
  have vo:IsOpen V:=k.isOpen_image_of_subset_source Uo uk
  have invU(y:SpaceModel)(h:y∈V):k.symm y∈U:=by
    obtain ⟨w,wu,rfl⟩:=h
    rwa [k.left_inv (uk wu)]
  let g (y:SpaceModel):K:=if h:k.symm y∈K then ⟨k.symm y,h⟩ else x₀
  have gr(y:SpaceModel)(h:y∈V):(g y).val=k.symm y:=by simp only [g,dif_pos (uK (invU y h))]
  have gc:ContinuousOn g V:=by
    rw [continuousOn_iff_continuous_restrict]
    have h:Continuous (fun y:V=>k.symm y.val):=
      continuousOn_iff_continuous_restrict.mp (k.continuousOn_symm.mono (image_subset_iff.2 (fun x hx=>k.map_source (uk hx))))
    have gg:Continuous (fun y:V=>(⟨k.symm y.val,uK (invU y.val y.property)⟩:K)):=
      h.subtype_mk _
    exact gg.congr (fun y=>Subtype.ext (gr y.val y.property).symm)
  let φ:OpenPartialHomeomorph K SpaceModel:={
    toPartialEquiv:={
      toFun:=fun x=>k x.val
      invFun:=g
      source:=Subtype.val⁻¹' U
      target:=V
      map_source':=fun x h=>⟨x.val,h,rfl⟩
      map_target':=fun y h=>by change (g y).val∈U; rw [gr y h];exact invU y h
      left_inv':=fun x h=>by
        apply Subtype.ext
        have r:k x.val∈V:=⟨x.val,h,rfl⟩
        change (g (k x.val)).val=x.val
        rw [gr _ r,k.left_inv (uk h)]
      right_inv':=fun y h=>by
        change k (g y).val=y
        rw [gr y h]
        exact k.right_inv ((image_subset_iff.2 (fun x hx=>k.map_source (uk hx)) : V⊆k.target) h) }
    open_source:=Uo.preimage continuous_subtype_val
    open_target:=vo
    continuousOn_toFun:=k.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h=>uk h)
    continuousOn_invFun:=gc}
  let e:=fun b=>actualFillingDouble_interior_chart d dc dn b φ dp
  refine ⟨e,fun _ _=>Iff.rfl,fun _=>rfl,fun _ _=>rfl,?_,?_⟩
  · intro b y h
    change (g y).val=k.symm y
    exact gr y h
  · intro b q h
    exact actualFillingDouble_interior_same_sheet d dc dn b φ dp q h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_actual_open_cartesian_annulus_of_the_retained_base_has_both_real_page_charts_with_the_same_original_harmonic_read
