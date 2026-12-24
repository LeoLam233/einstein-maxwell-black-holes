import C30RSeatEndsThePositiveGainOfOneGluedPartlyMissingTubeIsGloballyItsGenuineMiddleReadingAndOnEachOriginalArmTheVerySameSmoothObservedAngularScale
import C30RSeatEndsOneMeanOverTheActualAngularReturnStraightensTheGenuineMovingNormalScaleForEveryStationaryTimeWithoutASelectedAngularOrigin
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Differentiate on the open angular region actually being used, not merely
at its centre for each time separately. The integrations use one compact
*physical time* interval and always the same angular variable. -/
theorem one_true_positive_normal_scale_smooth_on_an_open_angular_room_has_a_smooth_finite_time_mean_on_that_same_room
 {X:Type*}[TopologicalSpace X][ChartedSpace Ω X][IsManifold 𝓘(ℝ,Ω) ∞ X]
 (T:ℝ)(tp:0<T)(g:ℝ×X→ℝ)(U:Set X)(uo:IsOpen U)
 (pg:∀s∈Icc (0:ℝ) T,∀y∈U,0<g (s,y))
 (sm:∀s∈Icc (0:ℝ) T,∀y∈U,ContMDiffAt (RModel.prod 𝓘(ℝ,Ω)) RModel ∞ g (s,y)):
 ∀y∈U,ContMDiffAt 𝓘(ℝ,Ω) RModel ∞ (fun y:X=>(∫s in (0:ℝ)..T,Real.log (g (s,y)))/T) y:=by
 classical
 intro x hx
 let I:=𝓘(ℝ,Ω)
 let e:=chartAt Ω x
 let K:=fun z:Ω×ℝ=>Real.log (g (z.2,e.symm z.1))
 let O:=e.target ∩ e.symm ⁻¹' U
 have op:IsOpen O:=e.symm.continuousOn.isOpen_inter_preimage e.open_target uo
 have base:x∈e.source:=mem_chart_source _ x
 have ctr:e x∈O:=⟨e.map_source base,by change e.symm (e x)∈U;rwa [e.left_inv base]⟩
 have written(y:Ω)(hy:y∈O)(s:ℝ)(hs:s∈Icc 0 T):ContDiffAt ℝ ∞ K (y,s):=by
   let IV:=𝓘(ℝ,Ω×ℝ)
   have f:ContMDiffAt IV I ∞ Prod.fst (y,s):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
   have t:ContMDiffAt IV RModel ∞ Prod.snd (y,s):=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
   have a:ContMDiffAt I I ∞ e.symm y:=(contMDiffOn_chart_symm (I:=I) (x:=x) y hy.1).contMDiffAt (e.open_target.mem_nhds hy.1)
   have pos:=pg s hs _ hy.2
   have lg:ContMDiffAt RModel RModel ∞ Real.log (g (s,e.symm y)):=contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr pos.ne')
   have writtenG:ContMDiffAt IV RModel ∞ (fun w:Ω×ℝ=>g (w.2,e.symm w.1)) (y,s):=(sm s hs _ hy.2).comp (y,s) (t.prodMk (a.comp _ f))
   exact contMDiffAt_iff_contDiffAt.mp (lg.comp (y,s) writtenG)
 have ds:=sheet_native_smooth_parameter_integral_on_open 0 T tp.le K O op written
 have ds0:ContDiffAt ℝ ∞ (fun y=>∫s in (0:ℝ)..T,K (y,s)) (e x):=(ds _ ctr).contDiffAt (op.mem_nhds ctr)
 have es:ContMDiffAt I I ∞ e x:=(contMDiffOn_chart (I:=I) (x:=x) x base).contMDiffAt (e.open_source.mem_nhds base)
 apply ((contMDiffAt_iff_contDiffAt.mpr (ds0.div_const T)).comp x es).congr_of_eventuallyEq
 filter_upwards [e.open_source.eventually_mem base] with y hy
 change (∫s in (0:ℝ)..T,Real.log (g (s,y)))/T=(∫s in (0:ℝ)..T,Real.log (g (s,e.symm (e y))))/T
 rw [e.left_inv hy]

/-- On a real arm of *that same* glued tube the normalization used in
the diagonal zero-time map is this native smooth function, pointwise on
the entire arm. The base point in the radial/angle chart is unchanged. -/
theorem the_one_actual_period_normalization_of_the_glued_material_clock_agrees_on_its_whole_open_arm_with_a_smooth_function_of_the_original_immersed_angular_mark
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(V:Set (edgeOf R.sectionSet))(inv:∀s y,y∈V→P s y∈V)
 (F:StationaryFlow ↥c.val)(fr:∀s y,(F.eval s y).val=P s y.val)
 (A:Set ↥c.val)(av:A⊆Subtype.val ⁻¹' V)(ai:∀s y,F.eval s y∈A↔y∈A)(T κ:ℝ)(tp:0<T)
 (g:ℝ→↥c.val→ℝ)(w:↥c.val→ℝ)(src:actualSameArmHasSmoothOriginalMultiplier R c P V inv A av κ w)
 (realRead:∀s y,y∈A→g s y=Real.exp (κ*s)*w y/w (F.eval s y)):
 ∃ch:ChartedSpace Ω ↥V,letI:ChartedSpace Ω ↥V:=ch
 let I:=𝓘(ℝ,Ω);let q:=fun y:↥V=>y.val.val.point
 IsManifold I ∞ ↥V ∧ ContMDiff I STModel ∞ q ∧ (∀y:↥V,∀l:Ω,l≠0→0<H.actualOrdinarySectionForm q y l l) ∧
 ∃u:↥V→ℝ,ContMDiff I RModel ∞ u ∧ ∀y:↥c.val,∀hy:y∈A,
    (∫s in (0:ℝ)..T,Real.log (g s y))/T=u ⟨y.val,av hy⟩:=by
 classical
 obtain ⟨ch,mn,feet,metric,mv,v,vs,vp,idv,gs⟩:=src
 letI :ChartedSpace Ω ↥V:=ch
 letI :IsManifold 𝓘(ℝ,Ω) ∞ ↥V:=mn
 let move:=fun z:ℝ×↥V=>(⟨P z.1 z.2.val,inv _ _ z.2.property⟩:↥V)
 let gain:=fun z:ℝ×↥V=>Real.exp (κ*z.1)*v z.2/v (move z)
 let u:=fun y:↥V=>(∫s in (0:ℝ)..T,Real.log (gain (s,y)))/T
 have pos(s:ℝ)(y:↥V):0<gain (s,y):=div_pos (mul_pos (Real.exp_pos _) (vp y)) (vp _)
 have fab:=one_true_positive_normal_scale_smooth_on_an_open_angular_room_has_a_smooth_finite_time_mean_on_that_same_room T tp gain univ isOpen_univ (fun s _ y _=>pos s y) (fun s _ y _=>gs (s,y))
 refine ⟨ch,mn,feet,metric,u,fun y=>fab y (mem_univ _),?_⟩
 intro y hy
 apply congrArg (fun t:ℝ=>t/T)
 apply intervalIntegral.integral_congr
 intro s _
 apply congrArg Real.log
 have my:F.eval s y∈A:=(ai s y).mpr hy
 have eq:(⟨(F.eval s y).val,av my⟩:↥V)=move (s,⟨y.val,av hy⟩):=Subtype.ext (fr s y)
 rw [realRead s y hy,idv y hy,idv _ my,eq]

/-- The marked middle is an open part of the actual bifurcation surface
because the original physical origin map is open. Thus its finite-time
normalization is smooth in actual middle coordinates on an open set, not
a limit on a compact set having no ambient interior. -/
theorem the_actual_reached_middle_reads_that_same_finite_time_normalization_in_its_own_open_set_of_original_bifurcation_marks
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(dyn:NativeMixedLabelDynamics R P k U b)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
 (L:Set H.originalPhysicalSeparatedDoubleSurface)(li:∀s m,m∈L→H.originalDoubleKillingLabel s m∈L)
 (leg:∀m∈L,SameOriginalMaterialObserverLegReading H B h m)
 (W:Set ↥c.val)(wo:IsOpen W)(wu:W⊆Subtype.val ⁻¹' U)
 (lread:∀m,m∈L↔∃y:↥c.val,y∈closure W ∧ ∃hv:y.val∈U,b ⟨y.val,hv⟩=m)
 (g:ℝ→↥c.val→ℝ)(gp:∀s y,0<g s y)(same:∀s y,∀hy:y∈W,∀hv:y.val∈U,g s y=theGenuineMarkedMiddleGain B h s (b ⟨y.val,hv⟩))
 (T:ℝ)(tp:0<T):
 let X:=H.originalPhysicalSeparatedDoubleSurface
 ∃(ch:ChartedSpace Ω X)(O:Set X)(w:X→ℝ),letI:ChartedSpace Ω X:=ch
   IsManifold 𝓘(ℝ,Ω) ∞ X ∧ IsOpen O ∧ O⊆L ∧ (∀m∈O,ContMDiffAt 𝓘(ℝ,Ω) RModel ∞ w m) ∧
   ∀y,∀hy:y∈W,let m:=b (⟨y.val,wu hy⟩:U);m∈O ∧ (∫s in (0:ℝ)..T,Real.log (g s y))/T=w m:=by
 classical
 intro X
 let C:=↥c.val;let E:=edgeOf R.sectionSet
 let O:=b '' ((Subtype.val:U→E) ⁻¹' ((Subtype.val:C→E) '' W))
 let gain:=fun z:ℝ×X=>theGenuineMarkedMiddleGain B h z.1 z.2
 let w:=fun m:X=>(∫s in (0:ℝ)..T,Real.log (gain (s,m)))/T
 letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 obtain ⟨l,eq⟩:=c.property
 have co:IsOpen c.val:=eq ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).1.isOpen
 have oo:IsOpen O:=dyn.originOpen _ (((co.isOpenEmbedding_subtypeVal.isOpenMap _ wo).preimage continuous_subtype_val))
 have data(m:X)(mo:m∈O):∃y:C,∃hy:y∈W,b ⟨y.val,wu hy⟩=m:=by
   obtain ⟨z,hz,hm⟩:=mo
   obtain ⟨y,hy,yeq⟩:=hz
   exact ⟨y,hy,(congrArg b (Subtype.ext yeq)).trans hm⟩
 have inside:O⊆L:=by
   intro m hm
   obtain ⟨y,hy,eq⟩:=data m hm
   exact (lread m).mpr ⟨y,subset_closure hy,wu hy,eq⟩
 obtain ⟨ch,mn,space⟩:=the_two_original_marked_axis_readings_of_the_signed_middle_make_the_normal_multiplier_in_that_same_frame_jointly_smooth_near_each_actual_source_and_recipient H B h L leg
 letI :ChartedSpace Ω X:=ch
 letI :IsManifold 𝓘(ℝ,Ω) ∞ X:=mn
 have pos(s:ℝ)(m:X)(hm:m∈O):0<gain (s,m):=by
   obtain ⟨y,hy,eq⟩:=data m hm
   rw [←eq]
   change 0<theGenuineMarkedMiddleGain B h s (b ⟨y.val,wu hy⟩)
   rw [←same s y hy (wu hy)];exact gp s y
 have sm(s:ℝ)(m:X)(hm:m∈O):ContMDiffAt (RModel.prod 𝓘(ℝ,Ω)) RModel ∞ gain (s,m):=space (s,m) (inside hm) (li s m (inside hm))
 have ws:=one_true_positive_normal_scale_smooth_on_an_open_angular_room_has_a_smooth_finite_time_mean_on_that_same_room T tp gain O oo (fun s _ m hm=>pos s m hm) (fun s _ m hm=>sm s m hm)
 refine ⟨ch,O,w,mn,oo,inside,ws,?_⟩
 intro y hy
 have hv:=wu hy
 refine ⟨⟨⟨y.val,hv⟩,⟨y,hy,rfl⟩,rfl⟩,?_⟩
 apply congrArg (fun a:ℝ=>a/T)
 apply intervalIntegral.integral_congr
 intro s _
 exact congrArg Real.log (same s y hy hv)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.one_true_positive_normal_scale_smooth_on_an_open_angular_room_has_a_smooth_finite_time_mean_on_that_same_room
#print axioms EMClassification.C30RSeatEnds.the_one_actual_period_normalization_of_the_glued_material_clock_agrees_on_its_whole_open_arm_with_a_smooth_function_of_the_original_immersed_angular_mark
#print axioms EMClassification.C30RSeatEnds.the_actual_reached_middle_reads_that_same_finite_time_normalization_in_its_own_open_set_of_original_bifurcation_marks
