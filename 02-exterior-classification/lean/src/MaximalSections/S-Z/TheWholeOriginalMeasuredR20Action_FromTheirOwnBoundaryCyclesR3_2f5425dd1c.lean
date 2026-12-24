import C30RTod5TheActualCompactMeasuredAngularActionHasOneCommonPositiveReturnFromItsOwnModTwoBoundaries
import C30RSeatEndsTheGenuineMixedAngularIsometryAtlasRecognizesTheSameMaterialCutAndTheSameRegisteredOriginAcrossIndependentPhaseChoicesInItsOwnCoordinates

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology TopologicalSpace
open ClassificationInput WedgeEdge Tod4 Tod3.Recovery Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "V₂" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)

private theorem c30rTod5_actual_open_angular_inclusion_derivative_injective
    {E:Type*} [TopologicalSpace E] [ChartedSpace V₂ E] [IsManifold I₂ ∞ E]
    (U:Opens E) (x:U) :
    Injective (mfderiv I₂ I₂ (fun y:U=>y.val) x) := by
  classical
  let i : U→E := Subtype.val
  let r : E→U := fun e=>if h:e∈U then ⟨e,h⟩ else x
  have re (y:U) : r (i y)=y := by
    change (if h:y.val∈U then (⟨y.val,h⟩ : U) else x)=y
    exact dif_pos y.property
  have read : i ∘ r =ᶠ[𝓝 (i x)] id := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    change (r y).val=y
    have ry : r y=⟨y,hy⟩ := dif_pos (show y∈U from hy)
    exact congrArg Subtype.val ry
  have rS : ContMDiffAt I₂ I₂ ∞ r (i x) := by
    apply (ContMDiffAt.subtypeVal_comp_iff U _ _).mp
    exact contMDiffAt_id.congr_of_eventuallyEq read
  have iS : ContMDiffAt I₂ I₂ ∞ i x := (contMDiff_subtype_val (U:=U)).contMDiffAt
  have der := mfderiv_comp (I:=I₂) (I':=I₂) (I'':=I₂) x
    (rS.mdifferentiableAt (by simp)) (iS.mdifferentiableAt (by simp))
  have same : r∘i=(id : U→U) := funext re
  rw [same,mfderiv_id] at der
  intro v w vw
  have d : ((mfderiv I₂ I₂ r (i x)) ∘L (mfderiv I₂ I₂ i x)) v =
      ((mfderiv I₂ I₂ r (i x)) ∘L (mfderiv I₂ I₂ i x)) w :=
    congrArg (mfderiv I₂ I₂ r (i x)) vw
  rw [←der] at d
  exact d

private theorem c30rTod5_the_actual_open_angular_chart_is_its_parent_chart_on_the_same_target_germ
    {E:Type*} [TopologicalSpace E] [ChartedSpace V₂ E]
    (U:Opens E) (x:U) {z:V₂} (hz:z∈(chartAt V₂ x).target) :
    z∈(chartAt V₂ x.val).target ∧
    (fun w=>((chartAt V₂ x).symm w).val) =ᶠ[𝓝 z] (chartAt V₂ x.val).symm := by
  let e := chartAt V₂ x.val
  change z∈(e.subtypeRestr ⟨x⟩).target at hz
  refine ⟨hz.1,?_⟩
  filter_upwards [(e.subtypeRestr ⟨x⟩).open_target.mem_nhds hz] with w wh
  exact e.subtypeRestr_symm_apply ⟨x⟩ wh

/-- The measured native R20 atlas is restricted to its original, open and
compact connected component. Restriction preserves the same metric
isometry and the original stationary action; its own angular mod-two
fillings therefore give a positive return on this component. This
works before fixing a normalized double-axis clock or a smooth log
writer. -/
theorem c30rTod5_the_actual_measured_R20_action_on_each_original_component_has_a_real_common_positive_return
    {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}
    {U:Set (edgeOf R.sectionSet)} {b:U→H.originalPhysicalSeparatedDoubleSurface}
    (dyn:NativeMixedLabelDynamics R F k U b) (uo:IsOpen U) (du:doubleEdgeOf R⊆U)
    (own:∀x:U,∀m:H.originalPhysicalSeparatedDoubleSurface,
      H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 m.val↔m=b x)
    (c:edgeComponents R.sectionSet)
    (filled:∀z:NativeChain (↥c.val) 1,nativeDel1 (↥c.val) z=0→
      ∃w:NativeChain (↥c.val) 2,nativeDel2 (↥c.val) w=z) :
    ∃p>0,∀y∈c.val,F p y=y := by
  classical
  let E:=edgeOf R.sectionSet
  obtain ⟨ch,A,g,mc,gp,gs,Fsm,Fiso,named,gram,rows,_,_⟩ :=
    the_angular_isometry_atlas_of_the_actual_signed_degree_keeps_the_original_cut_reader_at_ordinary_points_and_the_given_material_origin_reader_at_its_double_points
      R dyn uo du own
  letI : ChartedSpace V₂ E:=ch
  letI : IsManifold I₂ ∞ E:=mc
  letI : T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨x,hx⟩:=c.property
  have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
  have hc:IsClopen c.val:=hx ▸ geom.1
  have cp:IsCompact c.val:=hx ▸ geom.2.1
  have cc:IsConnected c.val:=hx ▸ geom.2.2.1
  let O:Opens E:=⟨c.val,hc.isOpen⟩
  let C:=↥O
  let center:C:=⟨x,show x∈c.val from hx ▸ mem_connectedComponent⟩
  letI : ChartedSpace V₂ C:=inferInstanceAs (ChartedSpace V₂ O)
  letI : IsManifold I₂ ∞ C:=inferInstanceAs (IsManifold I₂ ∞ O)
  letI : CompactSpace C:=isCompact_iff_compactSpace.mp cp
  letI : ConnectedSpace C:=isConnected_iff_connectedSpace.mp cc
  letI : SecondCountableTopology C:=ChartedSpace.secondCountable_of_sigmaCompact V₂ (M:=C)
  letI : MetricSpace C:=TopologicalSpace.metrizableSpaceMetric C
  letI : LocallyPathConnectedSpace C:=ChartedSpace.locallyPathConnectedSpace (H:=V₂) C
  letI : PathConnectedSpace C:=pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let i : C→E := Subtype.val
  have im:ContMDiff I₂ I₂ ∞ i:=contMDiff_subtype_val (U:=O)
  let D (y:C) : V₂→L[ℝ]V₂ := mfderiv I₂ I₂ i y
  have keep(s:ℝ)(y:C):F s y.val∈c.val:=by
    have path:Continuous (fun t:ℝ=>F t y.val):=dyn.motion.comp (continuous_id.prodMk continuous_const)
    have stay : range (fun t:ℝ=>F t y.val)⊆connectedComponent y.val :=
      (isPreconnected_range path).subset_connectedComponent ⟨0,dyn.zero y.val⟩
    exact hc.connectedComponent_subset y.property (stay ⟨s,rfl⟩)
  let P(s:ℝ)(y:C):C:=⟨F s y.val,keep s y⟩
  have Pm:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>P z.1 z.2) := by
    apply (ContMDiff.subtypeVal_comp_iff (I:=RModel.prod I₂) (I':=I₂) O _).mp
    exact Fsm.comp (contMDiff_fst.prodMk (im.comp contMDiff_snd))
  have iso(s:ℝ)(y:C) :
      D (P s y) ∘L mfderiv I₂ I₂ (P s) y =
      mfderiv I₂ I₂ (F s) (i y) ∘L D y := by
    have Pms:ContMDiff I₂ I₂ ∞ (P s):=Pm.comp (contMDiff_const.prodMk contMDiff_id)
    calc
      _=mfderiv I₂ I₂ (i∘P s) y := (mfderiv_comp (I:=I₂) (I':=I₂) (I'':=I₂) y
        ((im.contMDiffAt).mdifferentiableAt (by simp)) ((Pms.contMDiffAt).mdifferentiableAt (by simp))).symm
      _=mfderiv I₂ I₂ (F s∘i) y := rfl
      _=_:=mfderiv_comp (I:=I₂) (I':=I₂) (I'':=I₂) y
        (((Fiso s).1.contMDiffAt).mdifferentiableAt (by simp)) ((im.contMDiffAt).mdifferentiableAt (by simp))
  let γ(y:C) : V₂→L[ℝ]V₂→L[ℝ]ℝ := (g (i y)).bilinearComp (D y) (D y)
  let G (y:C)(z:V₂) : V₂→L[ℝ]V₂→L[ℝ]ℝ :=
    let f : V₂→E := (A (i y)).chart.symm
    let d : V₂→L[ℝ]V₂ := mfderiv I₂ I₂ f z
    (g (f z)).bilinearComp d d
  have Gread(y:C)(z:V₂)(hz:z∈(A (i y)).chart.target)(v w:V₂):
      G y z v w=(A (i y)).gram z v w := gram (i y) z hz v w
  have pulled (y:C)(z:V₂)(hz:z∈(chartAt V₂ y).target) :
      z∈(A (i y)).chart.target ∧
      (i ∘ (chartAt V₂ y).symm)=ᶠ[𝓝 z] (A (i y)).chart.symm := by
    have h:= c30rTod5_the_actual_open_angular_chart_is_its_parent_chart_on_the_same_target_germ O y hz
    change z∈(chartAt V₂ (i y)).target ∧
      (i ∘ (chartAt V₂ y).symm)=ᶠ[𝓝 z] (chartAt V₂ (i y)).symm at h
    rw [named (i y)] at h
    exact h
  have back (y:C)(z:V₂)(hz:z∈(chartAt V₂ y).target)(v w:V₂) :
      γ ((chartAt V₂ y).symm z) (mfderiv I₂ I₂ (chartAt V₂ y).symm z v)
        (mfderiv I₂ I₂ (chartAt V₂ y).symm z w)=G y z v w := by
    let e:=chartAt V₂ y
    obtain ⟨ht,read⟩:=pulled y z hz
    have a : i (e.symm z)=(A (i y)).chart.symm z := read.self_of_nhds
    have md : MDifferentiableAt I₂ I₂ e.symm z :=
      ((contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=y)).contMDiffAt
        (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    let d : V₂→L[ℝ]V₂ := mfderiv I₂ I₂ e.symm z
    let F : V₂→E := (A (i y)).chart.symm
    let d' : V₂→L[ℝ]V₂ := mfderiv I₂ I₂ F z
    have chain : (show V₂→L[ℝ]V₂ from mfderiv I₂ I₂ (i∘(e.symm : V₂→C)) z)=D (e.symm z) ∘L d :=
      mfderiv_comp (I:=I₂) (I':=I₂) (I'':=I₂) z ((im.contMDiffAt).mdifferentiableAt (by simp)) md
    have comp : (show V₂→L[ℝ]V₂ from mfderiv I₂ I₂ (i∘(e.symm : V₂→C)) z)=d' := by
      have h := read.mfderiv_eq (I:=I₂) (I':=I₂)
      exact h
    have H : D (e.symm z) ∘L d=d' := chain.symm.trans comp
    change g (i (e.symm z)) ((D (e.symm z) ∘L d) v) ((D (e.symm z) ∘L d) w)=
      g (F z) (d' v) (d' w)
    rw [H,a]
  obtain ⟨p,pp,per⟩:=
    c30rTod5_the_actual_measured_stationary_angle_action_returns_at_one_true_positive_time_from_its_own_angular_mod_two_boundaries
      center P (fun y=>Subtype.ext (dyn.zero y.val)) (fun s t y=>Subtype.ext (dyn.add s t y.val))
      Pm γ G (by
        intro s y v w
        change g (i (P s y)) ((D (P s y) ∘L mfderiv I₂ I₂ (P s) y) v)
          ((D (P s y) ∘L mfderiv I₂ I₂ (P s) y) w)=g (i y) (D y v) (D y w)
        rw [iso]
        exact (Fiso s).2 (i y) (D y v) (D y w))
      back (fun y v w=>gs (i y) (D y v) (D y w))
      (fun y v hn=>gp (i y) (D y v) (by
        intro zv
        exact hn (c30rTod5_actual_open_angular_inclusion_derivative_injective O y (zv.trans (map_zero _).symm))))
      (by
        intro y z hz v w
        have h:=(pulled y z hz).1
        exact (rows (i y) z h v w).congr_of_eventuallyEq
          ((A (i y)).chart.open_target.eventually_mem h |>.mono (fun a A=>Gread y a A v w))) filled
  exact ⟨p,pp,fun y hy=>congrArg Subtype.val (per (⟨y,hy⟩:C))⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_actual_measured_R20_action_on_each_original_component_has_a_real_common_positive_return
