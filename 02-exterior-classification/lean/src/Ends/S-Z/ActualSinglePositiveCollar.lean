import C30RSeatEndsGenuineOrientedTimeSheet
import C30RSeatEndsTrueMaterialExterior
import C30RSeatEndsLocalPhysicalCollarCut
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Every genuine pure finite component of the SAME degree-one original
section produces a signed Gaussian transverse collar over its compact native
angular sheet. The entire positive half belongs to the original DOC for
every material time, with common positive width. Its quotient factors through
the zero-time reference for every height, with no injectivity imposed on the
actual recut. The metric and stationary Maxwell field read the same physical
transport on the whole tube. -/
theorem every_pure_finite_component_of_the_actual_original_degree_one_section_produces_its_own_uniform_positive_physical_DOC_collar_and_the_true_reference_quotient_for_every_material_height
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun y:C=>y.val.val.point
    ∃(chart:ChartedSpace (ℝ×ℝ) C)(P:StationaryFlow C)(T₀:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)),
      letI :ChartedSpace (ℝ×ℝ) C:=chart
      let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let D:=fun w=>mfderiv A STModel V w
      let Λ:=fun (r:ℝ)(w:ℝ×C)=>(V w,r • N w)
      let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (Λ r w)
      IsManifold I ∞ C ∧ ContMDiff I RModel ∞ T₀ ∧ (∃B:ℝ,∀y,|T₀ y|≤B) ∧
      (∀y,V (T₀ y,y)=q y) ∧ ContMDiff A I ∞ (fun z:ℝ×C=>P.eval z.1 z.2) ∧
      ContMDiff A STModel ∞ V ∧ (∀w,Injective (D w)) ∧
      (∀w a b,Q.g (V w) (D w a) (D w b)=H.actualOrdinarySectionForm q w.2 a.2 b.2) ∧
      (∀y a,a≠0→0<H.actualOrdinarySectionForm q y a a) ∧
      (∀w,Q.g (V w) (D w (1,0)) (Q.timeDirection (V w))<0) ∧
      (∀w,Q.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,Q.g (V w) (D w (0,a)) (N w)=0) ∧ Q.g (V w) (N w) (N w)=0) ∧
      (∀s w,H.stationaryPhase (orientedStationaryTime up s) (V w,N w)=(V (w.1+s,P.eval s w.2),N (w.1+s,P.eval s w.2))) ∧
      (∀t y,let e:=chartAt (ℝ×ℝ) y;let x:ℝ×(ℝ×ℝ):=(t,e y)
        let z:=fun v:ℝ×(ℝ×ℝ)=>(v.1,e.symm v.2);let p:=V (z x);let j:=extChartAt STModel p
        let F:=fun a:ℝ×(ℝ×(ℝ×ℝ))=>j (J a.1 (z a.2))
        (∃G:OpenPartialHomeomorph (ℝ×(ℝ×(ℝ×ℝ))) SpaceTimeModel,(0,x)∈G.source ∧
          j p∈G.target ∧ G=ᶠ[𝓝 (0,x)]F ∧ G.symm (j p)=(0,x) ∧ ContDiffAt ℝ ∞ G.symm (j p) ∧
          (∀ᶠ a in 𝓝 ((0:ℝ),x),G.symm (F a)=a) ∧ ∀ᶠ u in 𝓝 (j p),F (G.symm u)=u) ∧
        ∃η>0,∃O:Set (ℝ×(ℝ×ℝ)),IsOpen O ∧ x∈O ∧ ∀v∈Ioo (-η) η ×ˢ O,J v.1 (z v.2)∈j.source ∧
          ∀a:ℝ×(ℝ×(ℝ×ℝ)),immersionMetric (coordTensor Q.g p) F v a (1,0)=a.2.1) ∧
      (∀t y,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 (0,(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1) ∧
      (∃ε>0,∃j:↥(Ioo (0:ℝ) ε)→ℝ×C→H.actualOutsideOpen,
        (∀r w,(j r w).val=J r.val w) ∧
        (∀r t w,(j r (w.1+t,P.eval t w.2)).val=H.flow.eval (orientedStationaryTime up t) (j r w).val) ∧
        let b:=fun z:↥(Ioo (0:ℝ) ε)×C=>H.actualOrbitProjection (j z.1 (0,z.2))
        ∀h:↥(Ioo (0:ℝ) ε)×C→ℝ,∀z,H.actualOrbitProjection (j z.1 (h z,z.2))=b (z.1,P.eval (-(h z)) z.2)) ∧
      ∃δ>0,∀r∈Ioo (-δ) δ,∀w:ℝ×C,Q.Flight 1 (Λ r w) (Q.actualExpPhase (Λ r w)) ∧
        (∀s,J r (w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w)) ∧
        velocity (fun s:ℝ=>J r (w.1+s,P.eval s w.2)) 0=Q.T (J r w) ∧
        ∀s,∀a b:TVec (J r w),
          let L:=mfderiv STModel STModel (Q.flow.eval s) (J r w)
          Q.g (J r (w.1+s,P.eval s w.2)) (L a) (L b)=H.g (J r w) a b ∧
          Q.F (J r (w.1+s,P.eval s w.2)) (L a) (L b)=H.F (J r w) a b:=by
  classical
  intro C Q q
  obtain ⟨k,W,mk,wt,cx,P,B,h,K,man,zp,gp,ps,read,positive,isom,qs,ks,kr,rk,vs,ir,metric,action,speed,old,N,norm,equiv⟩:=
    each_pure_component_of_the_one_actual_degree_one_section_owns_its_full_smooth_oriented_material_clock_sheet_and_its_own_unique_stationary_transverse_null_on_all_true_time_levels R c up ord
  letI :ChartedSpace (ℝ×ℝ) ↥C:=cx
  letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,lc⟩:=c.property
  have compact:IsCompact C:=by change IsCompact c.val;rw [←lc];exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI :CompactSpace ↥C:=isCompact_iff_compactSpace.mp compact
  let A:StationaryFlow ↥C:=⟨P,zp,gp⟩
  let L:=fun x:C=>(q x,horizonObserverNormalize (Q.g (q x)) (k x.val).2.2 (W (q x)))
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
  refine ⟨cx,A,T₀,V,N,man,old.1,bnd,old.2,ps,vs,ir,gr,positive,sign,one,equiv,?_,signed,?_,?_⟩
  · intro t y
    exact (original_material_time_and_screen_give_a_real_local_inverse_and_the_exact_Gaussian_null_row_of_the_same_stationarily_transported_physical_exponential Q V γ N t y vs ir gr positive sign one).2
  · let J:=fun (r:ℝ)(w:ℝ×C)=>Q.actualExpBase (V w,r • N w)
    have outer(y:C):∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→J z.1 (0,z.2)∈H.outside:=by
      let f:=fun w:ℝ×C=>(w.1,((0:ℝ),w.2))
      have cv:Continuous f:=continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
      exact (cv.continuousAt.tendsto.eventually (signed 0 y)).mono (fun _ hz=>hz.mpr)
    obtain ⟨δ,dp,all⟩:=trueFields
    have ef(s:ℝ):Q.flow.eval s=H.flow.eval (orientedStationaryTime up s):=by cases up <;> rfl
    obtain ⟨ε,ep,_,j,ev,move,fac⟩:=the_whole_original_transported_positive_collar_is_in_the_actual_DOC_and_every_height_including_the_actual_recut_factors_through_its_own_genuine_zero_time_reference H A (orientedStationaryTime up) J δ dp outer (fun r hr t w=>((all r ⟨(neg_lt_zero.mpr dp).trans hr.1,hr.2⟩ w).2.2.1 t).trans (congrFun (ef t) _))
    exact ⟨ε,ep,j,ev,move,fac⟩
  · obtain ⟨δ,pos,all⟩:=trueFields
    refine ⟨δ,pos,?_⟩
    intro r hr w
    obtain ⟨flight,phase,flow,time,fields⟩:=all r hr w
    have ef(s:ℝ):Q.flow.eval s=H.flow.eval (orientedStationaryTime up s):=by cases up <;> rfl
    exact ⟨flight,fun s=>(flow s).trans (congrFun (ef s) _),time,fun s a b=>by
      have trueF:=fields s a b
      exact ⟨trueF.1.trans (congrArg (fun g:MetricField M=>g _ a b) gQ),trueF.2.trans (congrArg (fun f:MetricField M=>f _ a b) fQ)⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_pure_finite_component_of_the_actual_original_degree_one_section_produces_its_own_uniform_positive_physical_DOC_collar_and_the_true_reference_quotient_for_every_material_height
