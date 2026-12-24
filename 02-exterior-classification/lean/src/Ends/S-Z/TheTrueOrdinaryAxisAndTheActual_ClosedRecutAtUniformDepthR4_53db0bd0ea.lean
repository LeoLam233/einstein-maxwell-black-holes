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

/-- This gives the true injective *source* graph on a marked component;
it makes no one-sheet claim about its stationary projection or about
the angular shift induced by the section height. In particular a period
or invertible angular derivative is not a price for this step. It is
the selected original split boundary, not its ambient image, that
provides injectivity when two finite labels have the same event. -/
theorem an_actual_material_component_with_its_original_normal_exponential_and_ordered_fibre_produces_its_globally_injective_closed_section_source_at_some_uniform_depth_with_all_original_side_labels
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {mk:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(marks:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) mk)
    (c:edgeComponents R.sectionSet)[LocallyConnectedSpace ↥c.val]
    (i:↥c.val→H.originalPhysicalSeparatedDoubleSurface)(ic:Continuous i)
    (orig:∀y:↥c.val,H.OriginalSignedCutRayOrigin (mk y.val).1 (mk y.val).2 (i y).val)
    (diag:∀y:↥c.val,y.val.val.point∈H.HplusClosed∩H.HminusClosed→(i y).val=y.val.val)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)
    (reads:∀y:↥c.val,SameOriginalMaterialObserverLegReading H A h (i y))
    (w:↥c.val→ℝ)(wc:Continuous w)(d:ℝ)(dp:0<d):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let C:=↥c.val;let q:=fun m:X=>m.val.point
    let k:=fun m:X=>(A m).gaugedOutgoing (h m);let n:=fun m:X=>(A m).gaugedIncoming (h m)
    let phase:=originalCornerNormalPhase q k n;let F:=fun z:ℝ×ℝ×C=>H.actualExpBase (phase (i z.2.2) z.1 z.2.1)
    let J:=fun (r t:ℝ)(y:C)=>F (r*Real.exp (t+w y),r*Real.exp (-(t+w y)),y)
    let S₁:Set M:=(Subtype.val:H.outside→M) '' R.sectionSet
    (∀r∈Ioo 0 d,∀t:ℝ,∀y:C,J r t y∈H.outside)→
    (∀r∈Ioo 0 d,∀a b:ℝ,a<b→∀y:C,Chronological H.g H.timeDirection (J r a y) (J r b y))→
    (∀u v:ℝ,u*v=0→∀y:C,MaterialRoomAt F (u,v,y))→
      ∃a∈Ioo (0:ℝ) d,∃(t:ℝ×C→ℝ)(g:ℝ×C→M),ContinuousOn t (Ioo 0 a×ˢuniv) ∧
        ContinuousOn g (Ico 0 a×ˢuniv) ∧ (∀y:C,g (0,y)=y.val.val.point) ∧
        (∀z∈Ioo 0 a×ˢuniv,g z=J z.1 (t z) z.2 ∧ g z∈S₁) ∧
        (∀z∈Ioo 0 a×ˢuniv,∀s:ℝ,J z.1 s z.2∈closure S₁↔s=t z) ∧
        (Ioo 0 a×ˢ(univ:Set C)).InjOn g ∧
        ∀(y:C)(W:Set C),W∈𝓝 y→∀b>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,
          ∀p:H.outside,l.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a,r<b ∧ ∃m∈W,g (r,m)=p.val:=by
  classical
  intro X C q k n phase F J S₁ outside order axes
  obtain ⟨l,lc⟩:=c.property
  have compact:IsCompact c.val:=by
    rw [←lc]
    exact ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp compact
  let old:=fun y:C=>y.val.val.point
  have oc:Continuous old:=OriginalExteriorSideGerm.point_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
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
    by_cases db:y.val.val.point∈H.HplusClosed∩H.HminusClosed
    · have eq: (i y).val=y.val.val:=diag y db
      have mark:(i y).val∈edgeOf R.sectionSet:=eq.symm ▸ y.val.property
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
        R marks y.val db i y (orig y) A h hp w wc d dp (fun u v zero=>axes u v zero y) outside order
  obtain ⟨a,ap,ad,t,g,tc,gc,edge,graph,unique⟩:=
    the_true_positive_recut_patches_and_their_individual_marked_one_sided_physical_limits_give_a_global_closed_spacetime_graph_on_the_same_compact_angular_body R J old oc d dp order
      (fun y=>by
        obtain ⟨ε,ep,W,wo,wy,T,cl,cc,cut,lim,_⟩:=rooms y
        exact ⟨ε,ep,W,wo,wy,T,cl,cc,cut,lim⟩)
  have native(y:C):∃O∈𝓝 ((0:ℝ),y),(O ∩ (Ioo 0 a×ˢ(univ:Set C))).InjOn g:=by
    obtain ⟨ε,ep,W,wo,wy,T,_,_,given,_,u,v,_,room,_,pair⟩:=rooms y
    have glob:=rect y a ap univ isOpen_univ (mem_univ _)
    have eq:amp T=ᶠ[𝓝[plus] ((0:ℝ),y)] amp t:=by
      filter_upwards [glob,rect y ε ep W wo wy] with z za zε
      exact congrArg (fun s:ℝ=>(z.1*Real.exp (s+w z.2),z.1*Real.exp (-(s+w z.2)),z.2)) ((unique z za (T z)).mp (subset_closure (given z zε)))
    apply the_positive_raw_normal_pair_with_continuous_finite_axial_limit_and_product_radius_identifies_the_actual_half_room_source_without_a_smooth_log_at_the_edge
      y a g F u v (fun z=>z.1*Real.exp (t z+w z.2)) (fun z=>z.1*Real.exp (-(t z+w z.2))) room (pair.congr' eq)
    filter_upwards [glob] with z hz
    refine ⟨?_,(graph z hz).1⟩
    rw [Real.exp_neg]
    have nz:Real.exp (t z+w z.2)≠0:=Real.exp_ne_zero _
    field_simp [nz]
    <;> ring
  have read₀:=the_same_physical_positive_recut_of_an_attained_material_component_exhausts_every_nearby_original_section_point_on_its_own_label_inside_any_prescribed_neighbourhood_of_its_actual_source_angle
    R marks i (fun x:C=>x.val) orig diag A h hp reads w d dp outside axes a ap t g (fun z hz=>(graph z hz).1) unique
  have rd(y:C)(W:Set C)(wy:W∈𝓝 y)(b:ℝ)(bp:0<b):∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,
      ∀p:H.outside,l.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a,r<b ∧ ∃m∈W,g (r,m)=p.val:=read₀ y W wy b bp
  have contact:=angularly_local_exhaustion_of_the_original_marked_section_gives_the_true_positive_source_contact_at_every_finite_label R (fun x:C=>x.val) a g rd
  obtain ⟨δ,dd,inject⟩:=the_true_selected_half_rooms_of_the_actual_section_give_one_uniform_globally_injective_deep_source_even_when_different_finite_labels_have_the_same_spacetime_point R c a ap g gc edge
    (fun z hz=>by obtain ⟨p,hp,hit⟩:=(graph z hz).2;exact ⟨⟨p,hp⟩,hit.symm⟩) native contact
  have su:(Ioo 0 δ×ˢ(univ:Set C))⊆Ioo 0 a×ˢuniv:=fun z hz=>⟨⟨hz.1.1,hz.1.2.trans dd.2⟩,hz.2⟩
  have sc:(Ico 0 δ×ˢ(univ:Set C))⊆Ico 0 a×ˢuniv:=fun z hz=>⟨⟨hz.1.1,hz.1.2.trans dd.2⟩,hz.2⟩
  refine ⟨δ,⟨dd.1,dd.2.trans_le ad⟩,t,g,tc.mono su,gc.mono sc,edge,fun z hz=>graph z (su hz),fun z hz=>unique z (su hz),inject,?_⟩
  intro y W wy b bp
  filter_upwards [rd y W wy (min δ b) (lt_min dd.1 bp)] with l got
  intro p eq ps
  obtain ⟨r,rr,small,m,loc,re⟩:=got p eq ps
  exact ⟨r,⟨rr.1,small.trans_le (min_le_left _ _)⟩,small.trans_le (min_le_right _ _),m,loc,re⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_actual_material_component_with_its_original_normal_exponential_and_ordered_fibre_produces_its_globally_injective_closed_section_source_at_some_uniform_depth_with_all_original_side_labels
