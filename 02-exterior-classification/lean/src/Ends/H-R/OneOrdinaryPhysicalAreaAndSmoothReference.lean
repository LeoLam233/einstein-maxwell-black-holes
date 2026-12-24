import C30RSeatEndsSameMaterialAreaOnTheTrueReference
import C30RSeatEndsActualSmoothSignedGaussianChart
import C30RSeatEndsActualSinglePositiveCollar
open Set Filter Function Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- The signed inverse-branch integral, with its actual angular measure, belongs
to this MATERIAL action, not to another choice of stationary parametrization. -/
def ReferenceCarriesItsPhysicalArea {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
    (H:ClassificationInput (M:=M) (S:=S))(q:C→M)(P:StationaryFlow C):Prop:=
  letI :MeasurableSpace C:=borel C;letI :BorelSpace C:=⟨rfl⟩
  let I:=𝓘(ℝ,LabelPlane)
  ∃(A:ActualOriginalAngleMetricAtlas C)(ν:Measure C),
    IsFiniteMeasure ν ∧ (∀i,ν.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source) ∧
    (∀i y,A.metric i y=spherePairMatrix (E:=SpaceTimeModel) (H.g (q ((A.chart i).symm y))) (mfderiv I STModel (q∘(A.chart i).symm) y)) ∧
    (∀i y,y∈(A.chart i).target→0<A.realDensity i y) ∧
    (∀s,MeasurePreserving (P.eval s) ν ν) ∧ SamePhysicalReferenceChartCount P.eval A ν

theorem the_same_original_material_clock_and_induced_positive_screen_produce_their_own_reference_angular_area_and_exact_degree_integral
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    [ChartedSpace (ℝ×ℝ) ↥c.val][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥c.val]
    (P:StationaryFlow ↥c.val)(s:ℝ→ℝ)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M):
    let C:=c.val;let q:=fun y:C=>y.val.val.point;let I:=𝓘(ℝ,ℝ×ℝ);let B:=RModel.prod I
    let D:=fun w=>mfderiv B STModel V w;let γ:=H.actualOrdinarySectionForm q
    ContMDiff I RModel ∞ u→ContMDiff B STModel ∞ V→ContMDiff B I ∞ (fun z:ℝ×C=>P.eval z.1 z.2)→
    (∀a,V (u a,a)=q a)→(∀w a b,H.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2)→
    (∀x v,v≠0→0<γ x v v)→(∀t a,V (t,P.eval t a)=H.flow.eval (s t) (V (0,a)))→ReferenceCarriesItsPhysicalArea H q P:=by
  classical
  intro C q I B D γ us vs ps mark metric positive move
  letI :MeasurableSpace ↥C:=borel C
  letI :BorelSpace ↥C:=⟨rfl⟩
  obtain ⟨qs,geo⟩:=angular_isometry_on_the_true_material_reference_is_forced_by_the_actual_stationary_motion_and_its_exact_spacetime_pullback H q P s u V us vs ps mark metric move
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨x,xc⟩:=c.property
  have comp:IsCompact C:=by change IsCompact c.val;rw [←xc];exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x).2.1
  letI :CompactSpace ↥C:=isCompact_iff_compactSpace.mp comp
  have cx0:connectedComponent x=C:=xc
  letI :Nonempty ↥C:=⟨⟨x,cx0 ▸ mem_connectedComponent⟩⟩
  letI :SecondCountableTopology ↥C:=ChartedSpace.secondCountable_of_sigmaCompact (ℝ×ℝ) (M:=↥C)
  letI :MetricSpace ↥C:=TopologicalSpace.metrizableSpaceMetric ↥C
  obtain ⟨e,ce,sm,rev⟩:=a_native_two_dimensional_angle_manifold_on_the_real_marked_component_comes_with_a_genuine_open_smooth_label_plane_cover C
  obtain ⟨A,ch,met,keep⟩:=a_genuine_smooth_physical_screen_with_its_native_local_angular_parameters_has_its_own_two_metric_area_atlas_and_every_angular_isometry_preserves_that_same_atlas H q qs e ce sm rev
  obtain ⟨ν,fin,area⟩:=A.same_actual_label_area_exists
  letI :IsFiniteMeasure ν:=fin
  have S(s:ℝ):ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) ∞ (P.eval s):=ps.comp (contMDiff_const.prodMk contMDiff_id)
  let φ:ℝ→C≃ₜC:=fun s=>
    { toFun:=P.eval s
      invFun:=P.eval (-s)
      left_inv:=by intro y;rw [←P.add,neg_add_cancel,P.zero]
      right_inv:=by intro y;rw [←P.add,add_neg_cancel,P.zero]
      continuous_toFun:=(S s).continuous
      continuous_invFun:=(S (-s)).continuous }
  have iso(s:ℝ):A.Isometry (φ s):=keep (φ s) (S s) (geo s)
  have den(i:C)(z:LabelPlane)(hz:z∈(A.chart i).target):0<A.realDensity i z:=by
    rw [ch] at hz
    let x:↥C:=(e i).symm z
    have es:= (sm i).contMDiffAt ((e i).open_source.mem_nhds ((e i).map_target hz))
    have rs:=(rev i).contMDiffAt ((e i).open_target.mem_nhds hz)
    have price:=the_original_positive_screen_pays_strict_determinant_and_full_two_metric_density_in_each_of_its_genuine_working_angular_charts H q (e i) z hz qs.contMDiffAt es rs (positive x)
    change 0<Real.sqrt |(A.metric i z).det|
    rw [met];exact price.2
  refine ⟨A,ν,fin,area,?_,den,?_,?_⟩
  · rw [ch];exact met
  · exact fun s=>A.same_actual_label_area_measurePreserving ν area (φ s) (iso s)
  · intro a b ab h v hp vp along i T inside smooth f fc K kc kt off
    exact a_single_original_chart_inverse_and_its_actual_angle_shift_on_the_same_radial_interval_have_the_same_physically_normalized_mass H A φ ν area ps.continuous P.zero P.add iso a b ab h v hp vp along i (den i) T inside smooth f fc K kc kt off

theorem every_ordinary_label_component_of_the_original_degree_section_has_one_physical_reference_with_its_same_angular_degree_integral_both_smooth_inverse_jets_and_the_original_fields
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
      ReferenceCarriesItsPhysicalArea H q P ∧
      (∀t y,let E:=ℝ×(ℝ×ℝ);let e:=chartAt (ℝ×ℝ) y;let Z:=fun z:E=>(z.1,e.symm z.2)
        let x:E:=(t,e y);let p:=V (Z x);let j:=extChartAt STModel p
        let F:=fun z:ℝ×E=>j (J z.1 (Z z.2))
        ∃(G:OpenPartialHomeomorph (ℝ×E) SpaceTimeModel)(O:Set (ℝ×E)),IsOpen O ∧ (0,x)∈O ∧ O⊆G.source ∧ EqOn F G O ∧
          ∀z∈O,J z.1 (Z z.2)∈j.source ∧
            ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ (fun z:ℝ×E=>J z.1 (Z z.2)) z ∧
            ContDiffAt ℝ ∞ F z ∧ ContDiffAt ℝ ∞ G.symm (F z) ∧
            (∃B:(ℝ×E)≃L[ℝ]SpaceTimeModel,HasFDerivAt F (B:(ℝ×E)→L[ℝ]SpaceTimeModel) z) ∧
            ∀v:ℝ×E,immersionMetric (coordTensor Q.g p) F z v (1,0)=v.2.1) ∧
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
  obtain ⟨cx,P,u,V,N,man,us,ub,mark,ps,vs,rank,metric,pos,direction,normal,eqv,_,side,entered,fields⟩:=
    every_pure_finite_component_of_the_actual_original_degree_one_section_produces_its_own_uniform_positive_physical_DOC_collar_and_the_true_reference_quotient_for_every_material_height R c up ord
  letI :ChartedSpace (ℝ×ℝ) ↥C:=cx
  letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  have gQ:Q.g=H.g:=by cases up <;> rfl
  have move(t:ℝ)(a:C):V (t,P.eval t a)=H.flow.eval (orientedStationaryTime up t) (V (0,a)):=by
    have he:=congrArg Prod.fst (eqv t (0,a))
    change H.flow.eval (orientedStationaryTime up t) (V (0,a))=V (0+t,P.eval t a) at he
    simpa only [zero_add] using he.symm
  have gm:∀w a b,H.g (V w) (mfderiv (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel V w a) (mfderiv (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel V w b)=H.actualOrdinarySectionForm q w.2 a.2 b.2:=by rw [←gQ];exact metric
  have area:=the_same_original_material_clock_and_induced_positive_screen_produce_their_own_reference_angular_area_and_exact_degree_integral R c P (orientedStationaryTime up) u V us vs ps mark gm pos move
  exact ⟨cx,P,u,V,N,man,us,ub,mark,ps,vs,rank,metric,pos,direction,normal,eqv,area,fun t y=>each_native_material_angle_and_physical_time_level_has_one_true_two_sided_smooth_open_signed_exponential_chart_with_its_exact_radial_metric_row_on_every_point Q V (H.actualOrdinarySectionForm q) N t y vs rank metric pos direction normal,side,entered,fields⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_material_clock_and_induced_positive_screen_produce_their_own_reference_angular_area_and_exact_degree_integral
#print axioms EMClassification.C30RSeatEnds.every_ordinary_label_component_of_the_original_degree_section_has_one_physical_reference_with_its_same_angular_degree_integral_both_smooth_inverse_jets_and_the_original_fields
