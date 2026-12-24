import C30RSeatEndsTheGenuinePurePhysicalReferencesOfBothTimeOrientationsAreFullyPaidInputsToTheOriginalGlobalStokesCountEvenForSpacelikeStationaryMotionR2
import C30RSeatEndsTheWholeOrientedOriginalMaterialSheetUsesTheSameCountedAngularMotionAndTheSamePhysicalGeneratorReturnWithOneCommonSurfaceGravityOnEveryOrdinaryLabel
import C30RSeatEndsTheSameOriginalOrdinaryMaterialCutMayBeRegisteredForCountingWithItsChosenPhysicalGeneratorClockItsOwnTransverseExponentialAndEveryRetainedPhysicalPrice
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


theorem a_real_pure_ordinary_reference_of_the_original_degree_section_can_be_registered_before_any_angular_return_with_its_own_actual_metric_and_angular_stationary_label_at_every_time
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}{k₁ U b}(dyn:NativeMixedLabelDynamics R F k₁ U b)
    (c:edgeComponents R.sectionSet)(up:Bool)(ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)):
    let C:=c.val;let q:=fun x:C=>x.val.val.point
    ∃(D:PhysicalReferenceForOneOriginalMark R c)(chart:ChartedSpace (ℝ×ℝ) C),
      letI :ChartedSpace (ℝ×ℝ) C:=chart
      let I:=𝓘(ℝ,ℝ×ℝ);let γ:=H.actualOrdinarySectionForm q
      IsManifold I ∞ C ∧ ContMDiff I STModel ∞ q ∧ ContMDiff (RModel.prod I) I ∞ (fun w:ℝ×C=>D.P.eval w.1 w.2) ∧
      (∀s (y:C),(D.P.eval s y).val=F (orientedStationaryTime up s) y.val) ∧
      (∀y a,a≠0→0<γ y a a) ∧
      (∀s y a b,γ (D.P.eval s y) (mfderiv I I (D.P.eval s) y a) (mfderiv I I (D.P.eval s) y b)=γ y a b) ∧
      NativePureAngleAreaAndItsMovingJacobian H q D.P ∧
      OriginalSameNativeOrdinarySourcePacket R c up D ∧
      ∃(u:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)) (ε:ℝ),
        OriginalPhysicalOrdinaryTubeForItsRegisteredReference R c up chart D.P u V N ∧
        let Q:=if up then H else H.horizonTimeReverse
        let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
        0<ε ∧ D.a≤ε ∧
        (∀x:↥(Ioo (0:ℝ) D.a)×C,∃hx:J (x.1.val,(0,x.2))∈H.outside,
          D.b x=H.actualOrbitProjection ⟨J (x.1.val,(0,x.2)),hx⟩) ∧
        ∃d>0,∀r∈Ioo (-d) d,∀y:C,let I4:=RModel.prod (RModel.prod I)
          ∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
            (r,0,y)∈G.source ∧ EqOn J G G.source ∧
            ∀z∈G.source,ContMDiffAt I4 STModel ∞ J z ∧ ContMDiffAt STModel I4 ∞ G.symm (J z):=by
  classical
  intro C q
  let Q:=if up then H else H.horizonTimeReverse
  obtain ⟨v,W,mv,wt,cx,P,B,h,K,data,act,pB⟩:=
    each_ordinary_component_of_the_same_signed_section_carries_the_actual_affine_return_on_its_own_generator_parameter_together_with_the_full_genuine_spacetime_and_angular_clock R c up ord
  letI :ChartedSpace (ℝ×ℝ) ↥C:=cx
  let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (v x.val).2.2 (W (q x)))
  have rd(s:ℝ)(y:C):ActualAffineRead H (L (P s y)) (H.stationaryPhase (orientedStationaryTime up s) (L y)) (B s y):=data.2.2.2.2.1 s y
  let edge:=the_actual_finite_horizon_edge_lies_on_the_two_original_closed_horizons R
  have mr(y:C):(k₁ y.val).1=up ∧ q y∈Q.Hplus ∧ Q.trueOrientedOrdinaryHorizonVelocity (q y) (k₁ y.val).2.2:=
    (dyn.mark.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation edge y.val up (ord _ y.property)).self_of_nhds
  have scale(y:C):∃d:ℝ,0<d ∧ L y=phaseScale d (k₁ y.val).2:=by
    have vr:Q.trueOrientedOrdinaryHorizonVelocity (q y) (v y.val).2.2:=
     ((mv.an_ordinary_point_has_a_whole_relative_neighborhood_with_one_physical_sign_and_the_correct_intrinsic_future_generator_for_that_orientation edge y.val up (ord _ y.property)).self_of_nhds).2.2
    obtain ⟨d,dp,eq⟩:=(Q.normalizing_either_native_clock_direction_of_a_genuine_ordinary_ray_by_any_future_observer_gives_a_positive_multiple_of_every_intrinsic_future_mark_and_the_same_original_affine_relation
       (q y) (mr y).2.1 (k₁ y.val).2.2 (v y.val).2.2 (W (q y)) (mr y).2.2 (Or.inl vr) (wt y.val)).1
    exact ⟨d,dp,Prod.ext (dyn.mark y.val).1.symm eq⟩
  have norm:=H.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator
  have rel:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
  have link(y:C):H.originalSameOrientedAffineGenerator (L y) (k₁ y.val).2:=by
    obtain ⟨d,dp,eq⟩:=scale y
    exact norm.1 _ _ d dp eq
  have marks(s:ℝ)(y:C):(P s y).val=F (orientedStationaryTime up s) y.val:=by
    let t:=orientedStationaryTime up s
    let target:=P s y
    have f: H.originalSameOrientedAffineGenerator (L target) (H.stationaryPhase t (L y)):=by
     have a:=rd s y
     exact ⟨(B s y).1,a.1,(B s y).2,a.2.1,a.2.2⟩
    have a:H.originalSameOrientedAffineGenerator (H.stationaryPhase t (k₁ y.val).2) (k₁ target.val).2:=
     rel.trans (rel.symm (norm.2 _ _ t (link y))) (rel.trans (rel.symm f) (link target))
    apply (dyn.realizes t y.val target.val).mp
    apply (H.the_true_finite_generator_label_relation_has_an_exact_normal_form_even_when_no_bifurcation_origin_exists_and_is_preserved_by_the_original_entire_stationary_group.2.1
      ((k₁ y.val).1,H.stationaryPhase t (k₁ y.val).2) (k₁ target.val) ((mr y).1.trans (mr target).1.symm)).mpr
    exact a
  obtain ⟨man,zp,gp,ps,read,positive,isom,qs,ks,kr,rk,vs,ir,metric,action,speed,old,N,norm,equiv⟩:=data
  letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,lc⟩:=c.property
  have compact:IsCompact C:=by change IsCompact c.val;rw [←lc];exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI :CompactSpace ↥C:=isCompact_iff_compactSpace.mp compact
  let A:StationaryFlow ↥C:=⟨P,zp,gp⟩
  let V:=fun w:ℝ×C=>(H.originalCenteredAffinePhase (L w.2) (K w)).1
  let D:=fun w=>mfderiv (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel V w
  let γ:=H.actualOrdinarySectionForm q
  let T₀:=fun y:C=>regularPhysicalSheetTime P (fun s z=>B s (P (-s) z)) h (0,y)
  have one(w:ℝ×C):Q.g (V w) (D w (1,0)) (N w)=1 ∧ (∀z:ℝ×ℝ,Q.g (V w) (D w (0,z)) (N w)=0) ∧ Q.g (V w) (N w) (N w)=0:=
    ⟨(norm w).1,(norm w).2.1,(norm w).2.2.1⟩
  have sign(w:ℝ×C):Q.g (V w) (D w (1,0)) (Q.timeDirection (V w))<0:=by obtain ⟨a,ap,dr,v,f⟩:=speed w;exact f
  have gQ:Q.g=H.g:=by cases up <;> rfl
  have fQ:Q.F=H.F:=by cases up <;> rfl
  have eq(s:ℝ)(w:ℝ×C):Q.stationaryPhase s (V w,N w)=(V (w.1+s,P s w.2),N (w.1+s,P s w.2)):=by
    have id:Q.stationaryPhase s (V w,N w)=H.stationaryPhase (orientedStationaryTime up s) (V w,N w):=by cases up <;> rfl
    exact id.trans (equiv s w)
  have gr(w:ℝ×C)(a b:ℝ×(ℝ×ℝ)):Q.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2:=by rw [gQ];exact metric w a b
  have bnd:∃b:ℝ,∀y:C,|T₀ y|≤b:=by
    have compactRange:IsCompact (range (fun y:C=>|T₀ y|)):=isCompact_range (old.1.continuous.abs)
    obtain ⟨b,hb⟩:=compactRange.bddAbove
    exact ⟨b,fun y=>hb (mem_range_self y)⟩
  have initial(y:C):(L y).1∈Q.Hplus:=by
    have hp:=ord y.val y.property
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ hp.1,H.horizonTimeReverse_chronoFuture.symm ▸ hp.2⟩
    · exact hp
  have honest:∀w:ℝ×C,V w∈Q.Hplus:=the_attained_affine_parameter_in_the_original_stationary_cocycle_always_gives_an_event_on_the_same_actual_visible_horizon H up P B L K zp gp read initial (fun w=>(kr w).1)
  have side:=(the_compact_smooth_native_material_sheet_and_its_actual_stationary_null_normal_pay_the_whole_positive_original_DOC_its_local_opposite_side_and_the_true_reference_factorization Q A V γ N vs ir gr positive sign one (fun w=>(norm w).2.2.2.1) honest eq).1
  have out:Q.outside=H.outside:=by cases up;exact H.horizonTimeReverse_outside;rfl
  have signed(t:ℝ)(y:C):∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),Q.actualExpBase (V z.2,z.1 • N z.2)∈H.outside ↔ 0<z.1:=by
    filter_upwards [side t y] with z hz
    exact ((Set.ext_iff.mp out (Q.actualExpBase (V z.2,z.1 • N z.2))).symm).trans hz
  have trueFields:=the_true_compact_native_clock_and_its_own_time_angle_metric_pay_a_single_uniform_positive_radius_for_every_genuine_physical_stationary_time_and_angle Q A V γ N vs ir gr positive sign one eq
  let Keep: (x:ChartedSpace (ℝ×ℝ) C)→(A:StationaryFlow C)→(u:C→ℝ)→(V:ℝ×C→M)→((w:ℝ×C)→TVec (V w))→Prop:=
    fun ch A u V N=>letI :ChartedSpace (ℝ×ℝ) C:=ch
      let I:=𝓘(ℝ,ℝ×ℝ);let γ:=H.actualOrdinarySectionForm q
      OriginalPhysicalOrdinaryTubeForItsRegisteredReference R c up ch A u V N ∧
      ContMDiff I STModel ∞ q ∧ (∀s (y:C),(A.eval s y).val=F (orientedStationaryTime up s) y.val) ∧
      (∀y a,a≠0→0<γ y a a) ∧
      (∀s y a b,γ (A.eval s y) (mfderiv I I (A.eval s) y a) (mfderiv I I (A.eval s) y b)=γ y a b)
  have original:OriginalPhysicalOrdinaryTubeForItsRegisteredReference R c up cx A T₀ V N:=by
    refine ⟨man,old.1,bnd,old.2,ps,vs,ir,gr,positive,sign,one,equiv,signed,?_⟩
    · let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (V w,r • N w)
      have outer(y:C):∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→J z.1 (0,z.2)∈H.outside:=by
        let f:=fun w:ℝ×C=>(w.1,((0:ℝ),w.2))
        have cv:Continuous f:=continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
        exact (cv.continuousAt.tendsto.eventually (signed 0 y)).mono (fun _ hz=>hz.mpr)
      obtain ⟨δ,dp,all⟩:=trueFields
      have ef(s:ℝ):Q.flow.eval s=H.flow.eval (orientedStationaryTime up s):=by cases up <;> rfl
      obtain ⟨ε,ep,_,j,ev,move,fac⟩:=the_whole_original_transported_positive_collar_is_in_the_actual_DOC_and_every_height_including_the_actual_recut_factors_through_its_own_genuine_zero_time_reference H A (orientedStationaryTime up) J δ dp outer (fun r hr t w=>((all r ⟨(neg_lt_zero.mpr dp).trans hr.1,hr.2⟩ w).2.2.1 t).trans (congrFun (ef t) _))
      exact ⟨ε,ep,j,ev,move,fac⟩
  have keep:Keep cx A T₀ V N:=⟨original,qs,marks,positive,isom⟩
  obtain ⟨D₁,ch,u,V₁,N₁,ε,found,pack⟩:=
    a_specified_ordinary_material_tube_with_its_retained_prices_produces_a_counting_reference_on_that_same_clock_and_exponential_with_all_original_separated_ownership R c up ord Keep ⟨cx,A,T₀,V,N,keep,original⟩
  have paid:OriginalSameNativeOrdinarySourcePacket R c up D₁:=⟨ch,u,V₁,N₁,ε,pack⟩
  obtain ⟨tube,sq,mk,pG,isoG⟩:=found
  obtain ⟨e₀,ea,m₁,sP,_,_,_,ref,_,_,_,reg,_,area,_,_,_⟩:=pack
  exact ⟨D₁,ch,m₁,sq,sP,mk,pG,isoG,area,paid,u,V₁,N₁,ε,tube,e₀,ea,ref,reg⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_real_pure_ordinary_reference_of_the_original_degree_section_can_be_registered_before_any_angular_return_with_its_own_actual_metric_and_angular_stationary_label_at_every_time
