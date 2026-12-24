import C30RSeatEndsOneObserverWritesTheActualTwoMovingMaterialNormalAxesSmoothlyOnItsWholeOpenFootprintR3
import C30RSeatEndsPhysicalChartLift
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_SEPARATED_CORNER_LABEL_HAS_THE_FULL_SMOOTH_TWO_NORMAL_EXPONENTIAL_GERM_OF_ITS_OWN_TWO_FOOT_FIELDS_WITH_A_REAL_INVERSE_FOR_BOTH_SIGNED_AXES_AND_ALL_ANGULAR_COORDINATES_R7
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def MaterialRoomAt {X Z:Type*}[TopologicalSpace X][TopologicalSpace Z](F:X→Z)(p:X):Prop:=
  ∃G:OpenPartialHomeomorph X Z,p∈G.source ∧ F=ᶠ[𝓝 p]G

private theorem material_room_is_open {X Z:Type*}[TopologicalSpace X][TopologicalSpace Z](F:X→Z):
    IsOpen {x:X|MaterialRoomAt F x}:=by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨e,src,germ⟩
  filter_upwards [e.open_source.mem_nhds src,eventually_eventually_nhds.mpr germ] with z ez gz
  exact ⟨e,ez,gz⟩

/-- In the SAME gauge corrected by the original physical observer, changing the
angles from the genuine separated body to the actual foot is a local homeomorphism,
not an inclusion of the body into the unseparated ambient corner.  The original
four signed coordinates retain their open physical inverse. -/
theorem a_single_original_registered_material_normal_chart_in_its_observer_gauge_has_its_four_dimensional_inverse_on_the_actual_separated_angular_body
    {H:ClassificationInput (M:=M) (S:=S)}(A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(l:H.originalPhysicalSeparatedDoubleSurface):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun x:X=>x.val.point;let p:=q l
    let B:=A l;let Y:=OriginalCornerTransversePlane B.room.axis;let e:=extChartAt STModel p
    let Q:=B.room.actualAngularLipImmersion;let η:=B.room.actualDoubleAngle∘q
    let k:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(B.foot i).flow) (y,0) ((0,1):Y×ℝ)
    let phase:=originalCornerNormalPhase q (fun x=>(A x).gaugedOutgoing (h x)) (fun x=>(A x).gaugedIncoming (h x))
    let F:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
    ∀(a b:Y→ℝ),ContDiffAt ℝ ∞ a 0→ContDiffAt ℝ ∞ b 0→0<a 0→0<b 0→η l=0→
    (∀ᶠ x:X in 𝓝 l,∀u v:ℝ,phase x u v=(Q (η x),chartBackward p (Q (η x))
       (u • (a (η x) • k true (η x))+v • (b (η x) • k false (η x)))))→MaterialRoomAt F (0,0,l):=by
  classical
  intro X q p B Y e Q η k phase F a b aS bS ap bp η0 phys
  let J:=fun z:ℝ×ℝ×Y=>H.actualExpBase (Q z.2.2,chartBackward p (Q z.2.2)
    (z.1 • (a z.2.2 • k true z.2.2)+z.2.1 • (b z.2.2 • k false z.2.2)))
  obtain ⟨U,N,uo,_,no,ln,σ,_,rd⟩:=B.the_selected_corner_angle_is_a_homeomorphism_onto_a_relatively_open_neighborhood_of_the_entire_separated_double_stratum_not_only_an_injective_map_into_its_projected_physical_image l.val l.property
  obtain ⟨c,src,_,lc,_,fw,_⟩:=the_original_centered_angle_patch_and_its_existing_reader_have_one_open_partial_homeomorphism_in_the_unchanged_true_ordinary_angle_plane (Homeomorph.refl Y) U N uo no σ ⟨l,ln⟩
  have cr(z:X)(hz:z∈c.source):c z=η z:=(fw ⟨z,src ▸ hz⟩).trans (rd ⟨z,src ▸ hz⟩)
  let i:=OpenPartialHomeomorph.refl ℝ
  let D:=i.prod (i.prod c)
  let z:ℝ×ℝ×X:=(0,0,l)
  have inside:z∈D.source:=⟨trivial,trivial,lc⟩
  have dz:D z=(0:ℝ×ℝ×Y):=Prod.ext rfl (Prod.ext rfl ((cr l lc).trans η0))
  have rep:∀ᶠ x in 𝓝 z,F x=J (D x):=by
    filter_upwards [((continuous_snd.comp continuous_snd).tendsto z).eventually phys,D.open_source.mem_nhds inside] with x fm sx
    change H.actualExpBase (phase x.2.2 x.1 x.2.1)=J (x.1,x.2.1,c x.2.2)
    rw [cr x.2.2 sx.2.2]
    exact congrArg H.actualExpBase (fm x.1 x.2.1)
  obtain ⟨_,_,_,rem,G,gx,_,gw,_,_,_,_⟩:=B.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges.self_of_nhds a b aS bS ap bp
  have d0:Tendsto D (𝓝 z) (𝓝 (0:ℝ×ℝ×Y)):=dz ▸ (D.continuousAt inside).tendsto
  let Bp:=chartAt SpaceTimeModel p
  have dom:∀ᶠ x in 𝓝 z,F x∈Bp.source:=by
    filter_upwards [d0.eventually rem,rep] with x ds eq
    rw [eq]
    simpa only [J,e,Bp,extChartAt_source] using ds.2
  have range0:D z∈D.target:=D.map_source inside
  have rD:Tendsto D.symm (𝓝 (D z)) (𝓝 z):=by
    have h:(Tendsto D.symm (𝓝 (D z)) (𝓝 (D.symm (D z)))) := (D.symm.continuousAt range0).tendsto
    simpa only [D.left_inv inside] using h
  apply a_true_written_spacetime_inverse_in_one_original_angle_room_is_a_native_local_inverse_of_the_actual_material_tube F z D Bp G inside (dz.symm ▸ gx) dom
  filter_upwards [rD.eventually rep,D.open_target.mem_nhds range0] with x real sx
  have eq:F (D.symm x)=J x:=real.trans (congrArg J (D.right_inv sx))
  change G x=Bp (F (D.symm x))
  rw [eq]
  exact gw x

theorem genuinely_local_four_dimensional_normal_inverses_on_a_compact_zero_section_have_one_uniform_signed_square
    {X Z:Type*}[TopologicalSpace X][TopologicalSpace Z](F:ℝ×ℝ×X→Z)(K:Set X)(kc:IsCompact K)
    (center:∀x∈K,MaterialRoomAt F (0,0,x)):
    ∃δ>0,∀x∈K,∀a b:ℝ,|a|<δ→|b|<δ→MaterialRoomAt F (a,b,x):=by
  let pack:=fun z:(ℝ×ℝ)×X=>(z.1.1,z.1.2,z.2)
  have cont:Continuous pack:=(continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  let V:=pack ⁻¹' {z|MaterialRoomAt F z}
  have vo:IsOpen V:=(material_room_is_open F).preimage cont
  have atZero:({(0:ℝ×ℝ)}:Set (ℝ×ℝ))×ˢK⊆V:=by
    rintro ⟨p,x⟩ ⟨px,xk⟩
    have eq:p=0:=px
    subst p
    exact center x xk
  obtain ⟨I,U,io,_,inc,all,box⟩:=generalized_tube_lemma isCompact_singleton kc vo atZero
  obtain ⟨δ,pos,rad⟩:=Metric.mem_nhds_iff.mp (io.mem_nhds (inc (mem_singleton (0:ℝ×ℝ))))
  refine ⟨δ,pos,?_⟩
  intro x hx a b ha hb
  have inBall:(a,b)∈Metric.ball (0:ℝ×ℝ) δ:=by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simpa only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero] using And.intro ha hb
  exact box (show ((a,b),x)∈I×ˢU from ⟨rad inBall,all hx⟩)

/-- The real zero-corner inverse and compactness give a single *open signed square*
on every original label in K.  No branch of the orbit projection, cut recut, or
nonzero derivative of any angular recut map is used. The two positive coefficient
functions keep their own original normalization and not necessarily reciprocal
coordinate values in the observer's arbitrary raw frame. -/
theorem the_same_physical_observer_on_a_compact_material_corner_body_supplies_one_uniform_square_of_true_normal_inverse_rooms_in_its_own_gauge
    (H:ClassificationInput (M:=M) (S:=S))(K:Set H.originalPhysicalSeparatedDoubleSurface)(kc:IsCompact K)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun x:X=>x.val.point
    ∃(h:X→ℝ), (∀x,0<h x) ∧ TrueMeasuredBoostSystem H A ∧
      let phase:=originalCornerNormalPhase q (fun x=>(A x).gaugedOutgoing (h x)) (fun x=>(A x).gaugedIncoming (h x))
      let F:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
      ∃δ>0,∀x∈K,∀a b:ℝ,|a|<δ→|b|<δ→MaterialRoomAt F (a,b,x):=by
  classical
  intro X q
  obtain ⟨ch,O,W,h,_,_,_,_,_,cover,_,hp,_,boost,axes⟩:=
    there_is_a_single_physical_moving_boost_system_with_two_smooth_observer_normalized_axis_fields_on_an_open_region_containing_any_original_compact_material_family H K kc A
  letI :ChartedSpace (ℝ×ℝ) X:=ch
  refine ⟨h,hp,boost,?_⟩
  intro phase F
  apply genuinely_local_four_dimensional_normal_inverses_on_a_compact_zero_section_have_one_uniform_signed_square F K kc
  intro x xk
  obtain ⟨a,b,sa,sb,ap,bp,center,_,frame⟩:=(axes x (cover ⟨x,xk,rfl⟩)).2
  exact a_single_original_registered_material_normal_chart_in_its_observer_gauge_has_its_four_dimensional_inverse_on_the_actual_separated_angular_body A h x a b sa sb ap bp center frame

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_physical_observer_on_a_compact_material_corner_body_supplies_one_uniform_square_of_true_normal_inverse_rooms_in_its_own_gauge
