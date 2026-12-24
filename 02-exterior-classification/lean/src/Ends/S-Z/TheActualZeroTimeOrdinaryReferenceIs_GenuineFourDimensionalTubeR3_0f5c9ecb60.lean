import C30RSeatEndsActualSinglePositiveCollar
import C30RSeatEndsOneCompactOrdinaryPhysicalReferenceHasUniformSmoothRooms
open Set Function Metric Filter Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The bounded cut time needs no transverse derivative nor orbitwise
monotonicity. At least one translate of the actual marked graph hits each
specified material point. Keep the size of this translate as well. -/
private theorem every_material_label_is_a_bounded_translate_of_a_mark_on_the_actual_cut
    {C:Type*}[TopologicalSpace C](P:StationaryFlow C)(pc:Continuous (fun w:ℝ×C=>P.eval w.1 w.2))
    (h:C→ℝ)(hc:Continuous h)(B:ℝ)(hb:∀y,|h y|≤B)(t:ℝ)(y:C):
    ∃s∈Icc (t-B) (t+B),∃z:C,P.eval s z=y ∧ h z+s=t:=by
  let a:=fun s:ℝ=>P.eval (-s) y
  let f:=fun s:ℝ=>h (a s)+s
  have ac:Continuous a:=pc.comp (continuous_neg.prodMk continuous_const)
  have fc:Continuous f:=(hc.comp ac).add continuous_id
  have b0:0≤B:=(abs_nonneg (h y)).trans (hb y)
  have low:f (t-B)≤t:=by
    change h (a (t-B))+(t-B)≤t
    linarith only [(le_abs_self _).trans (hb (a (t-B)))]
  have high:t≤f (t+B):=by
    change t≤h (a (t+B))+(t+B)
    linarith only [(abs_le.mp (hb (a (t+B)))).1]
  obtain ⟨s,hs,eq⟩:=intermediate_value_Icc (a:=t-B) (b:=t+B) (by linarith) fc.continuousOn ⟨low,high⟩
  refine ⟨s,hs,a s,?_,eq⟩
  change P.eval s (P.eval (-s) y)=y
  rw [←P.add,add_neg_cancel,P.zero]

theorem the_original_stationary_vector_is_in_the_true_material_tangent_image
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(up:Bool)(P:StationaryFlow C)
    (V:ℝ×C→M)(ps:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun w:ℝ×C=>P.eval w.1 w.2))
    (vs:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel ∞ V)
    (move:∀s w,V (w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (V w)):
    ∀w,∃a:ℝ×(ℝ×ℝ),mfderiv (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel V w a=H.T (V w):=by
  intro w
  let I:=𝓘(ℝ,ℝ×ℝ)
  let K:=RModel.prod I
  let s:=orientedStationaryTime up
  have s0:s 0=0:=by cases up <;> simp [s,orientedStationaryTime]
  have ss:ContMDiff RModel RModel ∞ s:=by
    cases up
    · exact contDiff_neg.contMDiff
    · exact contMDiff_id
  let W:=fun t:ℝ=>(w.1+s t,P.eval (s t) w.2)
  have W0:W 0=w:=by simp only [W,s0,add_zero,P.zero,Prod.mk.eta]
  have Wc:ContMDiff RModel K ∞ W:=(contMDiff_const.add ss).prodMk (ps.comp (ss.prodMk contMDiff_const))
  have eq:(V∘W)=(fun t:ℝ=>H.flow.eval t (V w)):=by
    funext t
    have v:s (s t)=t:=by cases up <;> simp [s,orientedStationaryTime]
    exact (move (s t) w).trans (congrArg (fun u:ℝ=>H.flow.eval u (V w)) v)
  have r:velocity (V∘W) 0=H.T (V w):=by rw [eq,(H.complete_generator (V w)).2,H.flow.zero]
  let a:=mfderiv RModel K W 0 (1:ℝ)
  have d:=mfderiv_comp_apply 0 (vs.mdifferentiable (by simp) (W 0)) (Wc.mdifferentiable (by simp) 0) (1:ℝ)
  have h:mfderiv K STModel V (W 0) a=H.T (V w):=d.symm.trans r
  refine ⟨a,?_⟩
  exact (congrArg (fun z:ℝ×C => (mfderiv K STModel V z (show ℝ×(ℝ×ℝ) from a) : SpaceTimeModel)) W0.symm).trans h

/-- A single raw pure-sign end of the degree-one R20 section gives the actual
reference and not a copy of an a-priori product model. Its entire zero-radius
sheet lies in the closure of D and in the original signed ordinary horizon.
The unrescaled original stationary field is in the image of the same true
sheet tangent at every time. Its outward half is in the actual D. On the
original zero-time reference sheet the exponential extends smoothly through
radius zero in the native physical coordinates. -/
theorem each_genuine_pure_component_pays_the_zero_radius_actual_DOC_trace_and_stationary_tangency_on_its_own_physical_positive_reference
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)(up:Bool)
    (ord:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus)):
    let C:=c.val;let Q:=if up then H else H.horizonTimeReverse;let q:=fun y:C=>y.val.val.point
    ∃(ch:ChartedSpace (ℝ×ℝ) C)(P:StationaryFlow C)(u:C→ℝ)(V:ℝ×C→M)(N:(w:ℝ×C)→TVec (V w)),
      letI :ChartedSpace (ℝ×ℝ) C:=ch
      let I:=𝓘(ℝ,ℝ×ℝ);let K:=RModel.prod I;let D:=fun w=>mfderiv K STModel V w
      let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
      IsManifold I ∞ C ∧ ContMDiff K STModel ∞ V ∧
      (∀w a b,H.g (V w) (D w a) (D w b)=H.actualOrdinarySectionForm q w.2 a.2 b.2) ∧
      (∀y v,v≠0→0<H.actualOrdinarySectionForm q y v v) ∧
      (∀y,V (u y,y)=q y) ∧ (∀w,J (0,w)=V w) ∧
      (∀w,V w∈Q.Hplus ∧ V w∈closure H.outside ∧ ∃a:ℝ×(ℝ×ℝ),D w a=H.T (V w)) ∧
      ∃ε>0,(∀r∈Ioo (0:ℝ) ε,∀w,J (r,w)∈H.outside) ∧
        (∀r∈Ioo (-ε) ε,∀y:C,ContMDiffAt (RModel.prod K) STModel ∞ J (r,(0,y))) ∧
        ∀r∈Ioo (0:ℝ) ε,∀s w,J (r,(w.1+s,P.eval s w.2))=H.flow.eval (orientedStationaryTime up s) (J (r,w)):=by
  classical
  intro C Q q
  obtain ⟨ch,P,u,V,N,man,us,⟨B,bnd⟩,old,ps,vs,ir,gm,pos,sgn,normal,origin,_,_,⟨ε,ep,j,jr,moved,_⟩,_⟩:=
    every_pure_finite_component_of_the_actual_original_degree_one_section_produces_its_own_uniform_positive_physical_DOC_collar_and_the_true_reference_quotient_for_every_material_height R c up ord
  letI :ChartedSpace (ℝ×ℝ) ↥C:=ch
  letI :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ ↥C:=man
  letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨l,lc⟩:=c.property
  have compact:IsCompact C:=by
    change IsCompact c.val;rw [←lc]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI :CompactSpace ↥C:=isCompact_iff_compactSpace.mp compact
  let J:=fun z:ℝ×(ℝ×C)=>Q.actualExpBase (V z.2,z.1 • N z.2)
  have gQ:Q.g=H.g:=by cases up <;> rfl
  have move(s:ℝ)(w:ℝ×C):V (w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (V w):=
    (congrArg Prod.fst (origin s w)).symm
  have tg:=the_original_stationary_vector_is_in_the_true_material_tangent_image H up P V ps vs move
  have mark(y:C):q y∈Q.Hplus:=by
    have mem:=ord y.val y.property
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ mem.1,H.horizonTimeReverse_chronoFuture.symm ▸ mem.2⟩
    · exact mem
  have genuine(w:ℝ×C):V w∈Q.Hplus ∧ V w∈closure H.outside:=by
    obtain ⟨s,_,z,pz,stamp⟩:=every_material_label_is_a_bounded_translate_of_a_mark_on_the_actual_cut P ps.continuous u us.continuous B bnd w.1 w.2
    have val:V w=H.flow.eval (orientedStationaryTime up s) (q z):=by
      have h:=move s (u z,z)
      simpa only [stamp,pz,old,Prod.mk.eta] using h
    let t:=orientedStationaryTime up s
    have ev:Q.flow.eval s=H.flow.eval t:=by cases up <;> rfl
    have lab:=original_actual_side_germ_base_point_in_exterior_closure H.outside (H.actualSeparatedStationaryHomeomorph t z.val.val)
    have hh:q z∈Q.Hplus:=mark z
    have movedQ:Q.flow.eval s (q z)∈Q.Hplus:=⟨Q.actual_Hplus_closed_stationary s hh.1,
      show q z∈(Q.flow.eval s) ⁻¹' chronoFuture Q.g Q.timeDirection Q.saturatedEnd from
        (Q.actual_chronoFuture_saturatedEnd_stationary_preimage s).symm ▸ hh.2⟩
    rw [val]
    exact ⟨ev ▸ movedQ,lab⟩
  obtain ⟨δ,dp,rooms⟩:=the_actual_compact_ordinary_angular_screen_and_its_inward_normal_give_one_uniform_signed_width_with_genuine_smooth_material_chart_inverses_near_every_zero_time_reference_point
    Q V (H.actualOrdinarySectionForm q) N vs ir gm pos sgn normal
  refine ⟨ch,P,u,V,N,man,vs,?_,pos,old,?_,fun w=>⟨(genuine w).1,(genuine w).2,tg w⟩,
    min ε δ,lt_min ep dp,?_,?_,?_⟩
  · intro w a b
    exact (congrArg (fun g:MetricField M=>g _ _ _) gQ.symm).trans (gm w a b)
  · intro w
    change Q.actualExpBase (V w,(0:ℝ) • N w)=V w
    rw [zero_smul]
    exact congrArg Prod.fst (Q.actualExpPhase_zero_launch _)
  · intro r hr w
    have h:r∈Ioo (0:ℝ) ε:=⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
    exact Eq.mp (congrArg (fun p:M => p∈H.outside) (jr ⟨r,h⟩ w)) (j ⟨r,h⟩ w).property
  · intro r hr y
    have h:r∈Ioo (-δ) δ:=⟨(neg_le_neg (min_le_right ε δ)).trans_lt hr.1,hr.2.trans_le (min_le_right _ _)⟩
    obtain ⟨F,inside,_,real⟩:=rooms r h y
    exact (real _ inside).1
  · intro r hr s w
    have h:r∈Ioo (0:ℝ) ε:=⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
    exact (jr ⟨r,h⟩ _).symm.trans ((moved ⟨r,h⟩ s w).trans (congrArg (H.flow.eval _) (jr ⟨r,h⟩ _)))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_genuine_pure_component_pays_the_zero_radius_actual_DOC_trace_and_stationary_tangency_on_its_own_physical_positive_reference

#print axioms EMClassification.C30RSeatEnds.the_original_stationary_vector_is_in_the_true_material_tangent_image
