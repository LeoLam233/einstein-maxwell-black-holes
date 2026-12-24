import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORDINARY_LABEL_OF_THE_SAME_COMPLETE_FINITE_EDGE_POSSESSES_A_CENTERED_PHYSICAL_GENERATOR_SCREEN_AND_ACTUAL_SMOOTH_TRANSVERSE_CLOCK_FROM_ITS_OWN_ORIGINAL_DEFINING_GERM_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_PHYSICAL_WRITERS_OF_THE_ORIGINAL_ORDINARY_EDGE_ARE_SMOOTH_ON_THEIR_ENTIRE_OPEN_SCREENS_BY_RECENTERING_AT_EACH_ACTUAL_LABEL_WITHOUT_ASSUMING_A_UNIFORM_ALL_ORDERS_IMPLICIT_FUNCTION_NEIGHBOURHOOD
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

open Tod4

/-- The component is an open subset of the actual, separated edge. Only the
sign of its genuine ordinary horizon is specified; coordinate screens,
their physical readers/writers, the smooth atlas and inclusion are produced. -/
theorem ClassificationInput.the_actual_ordinary_R20_component_has_its_own_physical_centered_screens
    [MeasurableSpace M][BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S)) (G:Set H.outside)(Gc:IsClosed G)(Pc:IsPreconnected G)
    (Nc:G.Nonempty)(mk:ActualS1CompleteMarkedMixedFiniteEdge H G):
    let Ed:=closure (actualS1OriginalInteriorLabels H G)∩{l|l.point∉H.outside}
    ∀(C:Set Ed),IsOpen C→∀u:Bool,(∀x:C,x.val.val.point∈(if u then H.Hplus else H.Hminus))→
      let J:=if u then H else H.horizonTimeReverse
      let q:=fun x:C=>x.val.val.point
      ∃(A:(i:C)→OriginalNormalizedSmoothNullLeafRoom J (q i))(e:C→OpenPartialHomeomorph C (ℝ×ℝ)),
        (∀i,i∈(e i).source) ∧
        (∀i x,x∈(e i).source→((A i).read (q x)).2.1=e i x ∧
          ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ (A i).read (q x)) ∧
        (∀i,ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘(e i).symm) (e i i)) ∧
        (∀i y,y∈(e i).target→ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel 1 (q∘(e i).symm) y) := by
  classical
  intro Ed C co upper ord J q
  have each(i:C):
      ∃A:OriginalNormalizedSmoothNullLeafRoom J (q i),∃e:OpenPartialHomeomorph C (ℝ×ℝ),
        i∈e.source ∧
          (∀x:C,x∈e.source→(A.read (q x)).2.1=e x ∧ ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ A.read (q x)) ∧
          ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘e.symm) (e i) ∧
          ∀y,y∈e.target→ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel 1 (q∘e.symm) y:=by
    obtain ⟨A,U,N,uo,no,_,a,y₀,h,y00,ay,h0,hs,hs1,rr,ww⟩:=
      H.every_ordinary_label_of_the_actual_whole_distinguished_finite_edge_gets_a_native_smooth_centered_generator_screen_from_its_own_marked_spacelike_germ G Gc Pc Nc mk i.val upper (ord i)
    obtain ⟨L,lS,_,_,lF,lR,lI⟩:=
      the_original_centered_angle_patch_and_its_existing_reader_have_one_open_partial_homeomorphism_in_the_unchanged_true_ordinary_angle_plane
        (Homeomorph.refl (ℝ×ℝ)) U N uo no a (a y₀)
    let _ :Nonempty C:=⟨i⟩
    let Z:=co.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val:C→Ed)
    have zapp(x:C):Z x=x.val:=congr_fun (co.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_apply _) x
    have zi:i∈Z.source:=by simp [Z]
    have zright(w:Ed)(wz:w∈Z.target):(Z.symm w).val=w:=(zapp _).symm.trans (Z.right_inv wz)
    let c:=Z.trans L
    have iN:i.val∈N:=ay ▸ (a y₀).property
    have ci:i∈c.source:=⟨zi,by change Z i∈L.source;rw [zapp,lS];exact iN⟩
    have ie:c i=0:=by
      change L (Z i)=0
      rw [zapp,←ay]
      exact (lF y₀).trans y00
    have ct: (0:ℝ×ℝ)∈c.target:=ie ▸ c.map_source ci
    have cy:c.symm (0:ℝ×ℝ)=i:=by rw [←ie];exact c.left_inv ci
    have rq(x:C)(hx:x∈c.source):(A.read (q x)).2.1=c x:=by
      have hZ:Z x∈L.source:=hx.2
      have hN:x.val∈N:=lS ▸ zapp x ▸ hZ
      let n:N:=⟨x.val,hN⟩
      have ra:=rr (a.symm n)
      rw [a.apply_symm_apply] at ra
      change (A.read x.val.val.point).2.1=L (Z x)
      rw [zapp];exact ra.trans (lR n).symm
    let B:=fun t:ℝ×ℝ=>(show OriginalGeneratorTubeParameters from (h t,(t,0)))
    let F:=A.toPhysical∘B
    have bp:B 0=0:=by change (h 0,((0:ℝ×ℝ),(0:ℝ)))=0;rw [h0];rfl
    have bsm:ContDiffAt ℝ ∞ B 0:=hs.prodMk (contDiffAt_id.prodMk contDiffAt_const)
    have F0:ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ F 0:=
      (show ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel ∞ A.toPhysical (B 0) from
        bp.symm ▸ A.smooth_to.self_of_nhds).comp 0 (contMDiffAt_iff_contDiffAt.mpr bsm)
    have bT:Tendsto B (𝓝 0) (𝓝 0):=bp ▸ bsm.continuousAt.tendsto
    have F1:∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel 1 F y:=by
      filter_upwards [hs1,bT.eventually A.smooth_to] with y hy ty
      exact (ty.of_le (by simp)).comp y
        (contMDiffAt_iff_contDiffAt.mpr (hy.prodMk (contDiffAt_id.prodMk contDiffAt_const)))
    have um:Filter.map (Subtype.val:U→ℝ×ℝ) (𝓝 y₀)=𝓝 0:=y00 ▸ uo.isOpenEmbedding_subtypeVal.map_nhds_eq y₀
    have old:∀ᶠ y in 𝓝 (0:ℝ×ℝ),∃hy:y∈U,(a ⟨y,hy⟩).val.val.point=F y:=by
      rw [←um];change ∀ᶠ t:U in 𝓝 y₀, ∃hy:t.val∈U,_
      exact ww.mono (fun t ht=>⟨t.property,ht⟩)
    have write:q∘c.symm=ᶠ[𝓝 0] F:=by
      filter_upwards [c.open_target.eventually_mem ct,old] with y hc hm
      obtain ⟨hU,hw⟩:=hm
      have zz:(c.symm y).val=L.symm y:=zright _ hc.2
      have raw:(c.symm y).val=(a ⟨y,hU⟩).val:=zz.trans (lI ⟨y,hU⟩)
      exact (congrArg (fun l:Ed=>l.val.point) raw).trans hw
    have qc:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    have qT:Tendsto (q∘c.symm) (𝓝 0) (𝓝 (q i)):=by
      rw [←cy];exact (qc.tendsto _).comp (c.symm.continuousAt ct).tendsto
    let Good:Set (ℝ×ℝ):={y| y∈c.target ∧ (q∘c.symm) y=F y ∧
      ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel 1 F y ∧
      ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ A.read ((q∘c.symm) y)}
    have gd:Good∈𝓝 0:=by
      filter_upwards [c.open_target.eventually_mem ct,write,F1,qT.eventually A.smooth_read] with y a b c' d
      exact ⟨a,b,c',d⟩
    obtain ⟨W,wg,wo,w0⟩:=_root_.mem_nhds_iff.mp gd
    let e:=(c.symm.restrOpen W wo).symm
    have ec:i∈e.source:=⟨ci,by change c i∈W;rw [ie];exact w0⟩
    have et(y)(hy:y∈e.target):y∈W:=hy.2
    refine ⟨A,e,ec,?_,?_,?_⟩
    · intro x hx
      have hx':x∈c.source:=hx.1
      have Gx:=wg (et (e x) (e.map_source hx))
      have back:c.symm (e x)=x:=c.left_inv hx'
      exact ⟨rq x hx',show ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ A.read (q x) from
        (by simpa only [Function.comp_apply,back] using Gx.2.2.2)⟩
    · change ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘c.symm) (c i)
      rw [ie];exact F0.congr_of_eventuallyEq write
    · intro y hy
      have wy:=et y hy
      have g:q∘c.symm=ᶠ[𝓝 y] F:=(wo.eventually_mem wy).mono fun x wx=>(wg wx).2.1
      exact (wg wy).2.2.1.congr_of_eventuallyEq g
  choose A e cent read base once using each
  exact ⟨A,e,cent,read,base,once⟩

theorem ClassificationInput.the_actual_ordinary_component_of_the_same_whole_marked_edge_is_a_smooth_two_surface_and_its_true_physical_projection_into_spacetime_is_smooth
    [MeasurableSpace M][BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S)) (G:Set H.outside)(Gc:IsClosed G)(Pc:IsPreconnected G)
    (Nc:G.Nonempty)(mk:ActualS1CompleteMarkedMixedFiniteEdge H G):
    let Ed:=closure (actualS1OriginalInteriorLabels H G)∩{l|l.point∉H.outside}
    ∀(C:Set Ed),IsOpen C→∀u:Bool,(∀x:C,x.val.val.point∈(if u then H.Hplus else H.Hminus))→
      ∃B:ChartedSpace (ℝ×ℝ) C,let _:ChartedSpace (ℝ×ℝ) C:=B
       IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C ∧ ContMDiff 𝓘(ℝ,ℝ×ℝ) STModel ∞ (fun x:C=>x.val.val.point) :=by
  classical
  intro Ed C co upper ord
  let J:=if upper then H else H.horizonTimeReverse
  let q:=fun x:C=>x.val.val.point
  obtain ⟨A,e,cent,read,base,once⟩ := H.the_actual_ordinary_R20_component_has_its_own_physical_centered_screens G Gc Pc Nc mk C co upper ord
  obtain ⟨B,man,sm,_⟩:=J.the_actual_ordinary_generators_and_centered_physical_writers_on_a_component_give_both_the_whole_smooth_angular_manifold_and_its_actual_smooth_map_into_spacetime_without_a_uniform_infinite_order_IFT_room
    q A e cent read base once
  exact ⟨B,man,sm⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_ordinary_component_of_the_same_whole_marked_edge_is_a_smooth_two_surface_and_its_true_physical_projection_into_spacetime_is_smooth
