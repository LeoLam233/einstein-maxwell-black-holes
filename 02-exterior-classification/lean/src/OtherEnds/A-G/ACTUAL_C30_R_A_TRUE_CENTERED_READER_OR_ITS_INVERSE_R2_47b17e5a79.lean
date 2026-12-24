import TOD6_OTHER_END_ACTUAL_C30R_THE_NATIVE_OPEN_SCREEN_HOMEOMORPHISM_OF_THE_ACTUAL_EDGE_HAS_THE_ORIGINAL_READER_AS_ITS_PARTIAL_COORDINATE_MAP_WITHOUT_CONVERTING_THE_TWO_REAL_ANGLES
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem shrinking_a_true_local_ordinary_projection_chart_at_its_original_center_makes_both_the_physical_source_germ_and_the_full_written_target_germ_hold_everywhere_in_the_same_open_chart
    {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](e:OpenPartialHomeomorph X Y)(x:X)(hx:x∈e.source)
    (A:X→Prop)(B:Y→Prop)(an:∀ᶠ v in 𝓝 x,A v)(bn:∀ᶠ y in 𝓝 (e x),B y):
    ∃E:OpenPartialHomeomorph X Y,x∈E.source ∧ (∀v:X,E v=e v) ∧ (∀y:Y,E.symm y=e.symm y) ∧
      (∀v∈E.source,v∈e.source ∧ A v) ∧ (∀y∈E.target,y∈e.target ∧ B y):=by
  obtain ⟨U,uA,uo,xu⟩:=_root_.mem_nhds_iff.mp an
  obtain ⟨V,vB,vo,xv⟩:=_root_.mem_nhds_iff.mp bn
  let O:=e.source∩U∩e⁻¹' V
  let R:=e.target∩V∩e.symm⁻¹' U
  have oo:IsOpen O:=by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have ca:ContinuousAt e a:=e.continuousOn.continuousAt (e.open_source.mem_nhds ha.1.1)
    exact inter_mem ((e.open_source.inter uo).mem_nhds ha.1) (ca.preimage_mem_nhds (vo.mem_nhds ha.2))
  have ro:IsOpen R:=by
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    have cb:ContinuousAt e.symm b:=e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hb.1.1)
    exact inter_mem ((e.open_target.inter vo).mem_nhds hb.1) (cb.preimage_mem_nhds (uo.mem_nhds hb.2))
  have enc:MapsTo e O R:=by
    intro a h
    refine ⟨⟨e.map_source h.1.1,h.2⟩,?_⟩
    change e.symm (e a)∈U;rw [e.left_inv h.1.1];exact h.1.2
  have dec:MapsTo e.symm R O:=by
    intro b h
    refine ⟨⟨e.map_target h.1.1,h.2⟩,?_⟩
    change e (e.symm b)∈V;rw [e.right_inv h.1.1];exact h.1.2
  let E:OpenPartialHomeomorph X Y:={
    toPartialEquiv:={
      toFun:=e
      invFun:=e.symm
      source:=O
      target:=R
      map_source':=enc
      map_target':=dec
      left_inv':=fun _ h=>e.left_inv h.1.1
      right_inv':=fun _ h=>e.right_inv h.1.1}
    open_source:=oo
    open_target:=ro
    continuousOn_toFun:=e.continuousOn.mono (fun _ h=>h.1.1)
    continuousOn_invFun:=e.symm.continuousOn.mono (fun _ h=>h.1.1)}
  exact ⟨E,⟨⟨hx,xu⟩,xv⟩,fun _=>rfl,fun _=>rfl,fun _ h=>⟨h.1.1,uA h.1.2⟩,fun _ h=>⟨h.1.1,vB h.1.2⟩⟩
end
end EMClassification
#print axioms EMClassification.shrinking_a_true_local_ordinary_projection_chart_at_its_original_center_makes_both_the_physical_source_germ_and_the_full_written_target_germ_hold_everywhere_in_the_same_open_chart
