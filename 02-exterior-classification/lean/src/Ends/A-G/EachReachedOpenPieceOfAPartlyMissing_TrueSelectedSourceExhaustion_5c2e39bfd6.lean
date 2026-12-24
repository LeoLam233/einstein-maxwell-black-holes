import C30RSeatEndsTheActualLocallyEmbeddedSelectedCofinalHalfRoomsHaveOneInjectivePositiveSourceThroughoutAUniformShelfEvenWhenThePhysicalRimRepeatsAnEventR4
import C30RSeatEndsTheRegisteredFullyMaterialComponentOfTheActualSignedSectionOwnsTheWholeSelectedSourceGermOfEveryOldMarkForItsVerySamePositiveRecutR6
import C30RSeatEndsTheTrueOrdinaryCutAtPositiveAffineDistanceFromItsOwnMaterialCornerHasOneContinuousPositiveRecutInTheSameBalancedGaugeAndConvergesToItsPhysicalPointR4
import C30RSeatEndsEveryRealDoublePointOfTheSameSectionSuppliesAClosedPhysicalPatchAndTheCorrectOpenHeightInTheActualObserverGaugeOfItsWholeComponentR7
import C30RSeatEndsTheActualPositiveHeightAndItsOneSidedSpacetimeLimitsGiveOneGlobalClosedPhysicalRecutOfTheSameCompactMaterialComponentR2
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-! The original angular body may be only an open subset of the component; no artificial compactification or bound for its height is used. -/
theorem each_observed_mark_of_an_open_reached_piece_has_a_locally_injective_genuine_positive_material_graph_of_the_same_section_exhausting_its_own_selected_label_at_arbitrarily_small_radius
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {mk:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(marks:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) mk)
    {C:Type*}[TopologicalSpace C](oldMark:C→edgeOf R.sectionSet)
    (i:C→H.originalPhysicalSeparatedDoubleSurface)(ic:Continuous i)
    (orig:∀y:C,H.OriginalSignedCutRayOrigin (mk (oldMark y)).1 (mk (oldMark y)).2 (i y).val)
    (diag:∀y:C,(oldMark y).val.point∈H.HplusClosed∩H.HminusClosed→(i y).val=(oldMark y).val)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)
    (reads:∀y:C,SameOriginalMaterialObserverLegReading H A h (i y))
    (w:C→ℝ)(wc:Continuous w)(d:ℝ)(dp:0<d):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
    let k:=fun m:X=>(A m).gaugedOutgoing (h m);let n:=fun m:X=>(A m).gaugedIncoming (h m)
    let phase:=originalCornerNormalPhase q k n;let F:=fun z:ℝ×ℝ×C=>H.actualExpBase (phase (i z.2.2) z.1 z.2.1)
    let J:=fun (r t:ℝ)(y:C)=>F (r*Real.exp (t+w y),r*Real.exp (-(t+w y)),y)
    let S₁:Set M:=(Subtype.val:H.outside→M) '' R.sectionSet
    (∀r∈Ioo 0 d,∀t:ℝ,∀y:C,J r t y∈H.outside)→
    (∀r∈Ioo 0 d,∀a b:ℝ,a<b→∀y:C,Chronological H.g H.timeDirection (J r a y) (J r b y))→
    (∀u v:ℝ,u*v=0→∀y:C,MaterialRoomAt F (u,v,y))→
      ∀y:C,∃a∈Ioo (0:ℝ) d,∃V:Set C,IsOpen V ∧ y∈V ∧ ∃T:ℝ×C→ℝ,
        ContinuousOn T (Ioo 0 a×ˢV) ∧ ContinuousOn (fun z:ℝ×C=>J z.1 (T z) z.2) (Ioo 0 a×ˢV) ∧
        (∀z∈Ioo 0 a×ˢV,J z.1 (T z) z.2∈S₁ ∧ ∀s:ℝ,J z.1 s z.2∈closure S₁↔s=T z) ∧
        Tendsto (fun z:ℝ×C=>J z.1 (T z) z.2) (𝓝[Ioi (0:ℝ)×ˢuniv] (0,y)) (𝓝 (oldMark y).val.point) ∧
        (∃O∈𝓝 ((0:ℝ),y),(O ∩ (Ioo 0 a×ˢ(univ:Set C))).InjOn (fun z:ℝ×C=>J z.1 (T z) z.2)) ∧
        ∀N∈𝓝 y,∀b>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 (oldMark y).val,
          ∀p:H.outside,l.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a,r<b ∧ ∃m∈V∩N,J r (T (r,m)) m=p.val:=by
  classical
  intro X q k n phase F J S₁ outside order axes
  let old:=fun y:C=>(oldMark y).val.point
  let plus:=Ioi (0:ℝ)×ˢ(univ:Set C)
  let amp:=fun (T:ℝ×C→ℝ)(z:ℝ×C)=>(z.1*Real.exp (T z+w z.2),z.1*Real.exp (-(T z+w z.2)),z.2)
  have rect(y:C)(ε:ℝ)(ep:0<ε)(W:Set C)(wo:IsOpen W)(wy:y∈W):
      ∀ᶠ z in 𝓝[plus] ((0:ℝ),y),z∈Ioo 0 ε×ˢW:=by
    have low:plus∈𝓝[plus] ((0:ℝ),y):=self_mem_nhdsWithin
    have rr:∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y),z.1<ε:=(continuous_fst.tendsto _).eventually (Iio_mem_nhds ep)
    have yy:∀ᶠ z:ℝ×C in 𝓝 ((0:ℝ),y),z.2∈W:=(continuous_snd.tendsto _).eventually (wo.mem_nhds wy)
    filter_upwards [low,mem_nhdsWithin_of_mem_nhds rr,mem_nhdsWithin_of_mem_nhds yy] with z hz r v
    exact ⟨⟨hz.1,r⟩,v⟩
  have rooms(y:C):∃ε>0,∃W:Set C,IsOpen W ∧ y∈W ∧ ∃T:ℝ×C→ℝ,
      ContinuousOn T (Ioo 0 ε×ˢW) ∧ ContinuousOn (fun z:ℝ×C=>J z.1 (T z) z.2) (Ioo 0 ε×ˢW) ∧
      (∀z∈Ioo 0 ε×ˢW,J z.1 (T z) z.2∈S₁) ∧
      Tendsto (fun z:ℝ×C=>J z.1 (T z) z.2) (𝓝[plus] (0,y)) (𝓝 (old y)) ∧
      ∃u v:ℝ,u*v=0 ∧ MaterialRoomAt F (u,v,y) ∧ F (u,v,y)=old y ∧
        Tendsto (amp T) (𝓝[plus] (0,y)) (𝓝 (u,v,y)):=by
    by_cases db:(oldMark y).val.point∈H.HplusClosed∩H.HminusClosed
    · have eq: (i y).val= (oldMark y).val:=diag y db
      have mark:(i y).val∈edgeOf R.sectionSet:=eq.symm ▸ (oldMark y).property
      obtain ⟨ε,ep,W,wo,wy,T,G,tc,gc,cut,center,pair⟩:=
        at_the_true_double_origin_the_original_positive_recut_has_its_both_actual_observer_normal_amplitudes_tending_to_zero_with_its_own_spacetime_event R i ic y mark A h (reads y) w wc
      let U:=Ioo (0:ℝ) ε×ˢW
      let V:=Ico (0:ℝ) ε×ˢW
      have uv:U⊆V:=fun z hz=>⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩
      have z0:((0:ℝ),y)∈V:=⟨⟨le_rfl,ep⟩,wy⟩
      have eventuallyU:=rect y ε ep W wo wy
      have within:𝓝[plus] ((0:ℝ),y)≤𝓝[V] ((0:ℝ),y):=le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (eventuallyU.mono (fun z hz=>uv hz)))
      have value:G (0,y)=old y:=center.trans (congrArg OriginalExteriorSideGerm.point eq)
      have ev0:F (0,0,y)=old y:=by
        have flight:=congrArg Prod.fst (H.actualExpPhase_eq_of_true_flight (Flight.rest (H:=H) (q (i y)) (show (0:ℝ)≤1 by norm_num)))
        change H.actualExpBase (q (i y),(0:ℝ) • k (i y)+(0:ℝ) • n (i y))=old y
        simp only [zero_smul,zero_add]
        exact flight.trans (congrArg OriginalExteriorSideGerm.point eq)
      refine ⟨ε,ep,W,wo,wy,T,tc,?_,fun z hz=>(cut z hz).1,?_,0,0,zero_mul _,axes 0 0 (zero_mul _) y,ev0,pair⟩
      · apply (gc.mono uv).congr
        exact fun z hz=>(cut z hz).2.symm
      · rw [←value]
        apply ((gc (0,y) z0).mono_left within).congr'
        exact eventuallyU.mono (fun z hz=>(cut z hz).2)
    · exact the_actual_two_material_normal_amplitudes_of_an_ordinary_positive_recut_converge_to_its_own_finite_outgoing_or_incoming_axis_point_in_the_original_spacetime_inverse_room
        R marks (oldMark y) db i y (orig y) A h hp w wc d dp (fun u v zero=>axes u v zero y) outside order
  have free:=(H.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events R.sectionSet R.acausal).1
  intro y
  obtain ⟨ε,ep,V,vo,vy,T,tc,gc,body,lim,u,v,edge,room,evt,amp_lim⟩:=rooms y
  let a:=min (d/2) ε
  have ap:0<a:=lt_min (half_pos dp) ep
  have ad:a<d:=(min_le_left (d/2) ε).trans_lt (half_lt_self dp)
  have leε:a≤ε:=min_le_right _ _
  let g:=fun z:ℝ×C=>J z.1 (T z) z.2
  have sub:(Ioo 0 a×ˢV)⊆Ioo 0 ε×ˢV:=fun z hz=>⟨⟨hz.1.1,hz.1.2.trans_le leε⟩,hz.2⟩
  have unique(z:ℝ×C)(hz:z∈Ioo 0 a×ˢV)(s:ℝ):J z.1 s z.2∈closure S₁↔s=T z:=by
    have inside:=subset_closure (body z (sub hz))
    have rr:z.1∈Ioo 0 d:=⟨hz.1.1,hz.1.2.trans ad⟩
    constructor
    · intro has
      rcases lt_trichotomy s (T z) with k|k|k
      · exact False.elim (free _ has _ inside (order _ rr _ _ k _))
      · exact k
      · exact False.elim (free _ inside _ has (order _ rr _ _ k _))
    · rintro rfl;exact inside
  have inj:∃O∈𝓝 ((0:ℝ),y),(O ∩ (Ioo 0 a×ˢ(univ:Set C))).InjOn g:=by
    apply the_positive_raw_normal_pair_with_continuous_finite_axial_limit_and_product_radius_identifies_the_actual_half_room_source_without_a_smooth_log_at_the_edge
      y a g F u v (fun z=>z.1*Real.exp (T z+w z.2)) (fun z=>z.1*Real.exp (-(T z+w z.2))) room amp_lim
    apply Eventually.of_forall
    intro z;refine ⟨?_,rfl⟩
    rw [Real.exp_neg];field_simp <;> ring
  refine ⟨a,⟨ap,ad⟩,V,vo,vy,T,tc.mono sub,gc.mono sub,fun z hz=>⟨body z (sub hz),unique z hz⟩,lim,inj,?_⟩
  let ip:=fun z:ℝ×ℝ×↥V=>(z.1,z.2.1,z.2.2.val)
  have ie:Topology.IsOpenEmbedding ip:=Topology.IsOpenEmbedding.id.prodMap (Topology.IsOpenEmbedding.id.prodMap vo.isOpenEmbedding_subtypeVal)
  have localAxis(u v:ℝ)(zero:u*v=0)(m:↥V):MaterialRoomAt (F∘ip) (u,v,m):=by
    obtain ⟨G,gs,gr⟩:=axes u v zero m.val
    obtain ⟨A,asrc,eq⟩:=ie.isLocalHomeomorph (u,v,m)
    refine ⟨A.trans G,⟨asrc,?_⟩,?_⟩
    · change A (u,v,m)∈G.source
      rw [←eq];exact gs
    · filter_upwards [(ie.continuous.tendsto (u,v,m)).eventually gr] with z hz
      change F (ip z)=G (A z);simpa only [←eq] using hz
  let cutV:=fun z:ℝ×↥V=>T (z.1,z.2.val)
  let graphV:=fun z:ℝ×↥V=>g (z.1,z.2.val)
  have chosen:=the_same_physical_positive_recut_of_an_attained_material_component_exhausts_every_nearby_original_section_point_on_its_own_label_inside_any_prescribed_neighbourhood_of_its_actual_source_angle
    R marks (fun m:↥V=>i m.val) (fun m:↥V=>oldMark m.val) (fun m=>orig m.val) (fun m=>diag m.val)
    A h hp (fun m=>reads m.val) (fun m=>w m.val) d dp (fun r hr s m=>outside r hr s m.val) localAxis a ap
    cutV graphV (fun z _=>rfl) (fun z hz s=>unique (z.1,z.2.val) ⟨hz.1,z.2.property⟩ s)
  intro N near b bp
  let yV:↥V:=⟨y,vy⟩
  have nn:(Subtype.val:↥V→C) ⁻¹' N∈𝓝 yV:=(continuous_subtype_val.tendsto yV) near
  filter_upwards [chosen yV _ nn b bp] with l hit
  intro p eq ps
  obtain ⟨r,hr,rb,m,hm,found⟩:=hit p eq ps
  exact ⟨r,hr,rb,m.val,⟨m.property,hm⟩,found⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_observed_mark_of_an_open_reached_piece_has_a_locally_injective_genuine_positive_material_graph_of_the_same_section_exhausting_its_own_selected_label_at_arbitrarily_small_radius
