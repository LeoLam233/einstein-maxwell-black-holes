import C30RSeatEndsTheSignedMiddleOfTheSameMarkedPhysicalComponentKeepsItsChosenObserverAndItsEntireNearbyPositiveNormalQuadrantInTheOriginalExteriorAtEveryAspectRatioR3
import C30RSeatEndsTheActualCompactMarkedBodyOwnsOneObserverWhoseTwoReadingsAreUsedByItsTrueZeroSectionInverse
import C30RSeatEndsEveryPositiveDoubleRayEntersTheSamePhysicalExterior
open Filter Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_same_original_observer_that_produces_the_signed_physical_inverse_and_independent_positive_quadrant_keeps_both_its_native_smooth_normal_leg_readings_on_the_whole_compact_middle
    (H:ClassificationInput (M:=M) (S:=S))(K:Set H.originalPhysicalSeparatedDoubleSurface)(kc:IsCompact K)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun x:X=>x.val.point
    ∃(O:Set M)(W:(p:M)→TVec p)(h:X→ℝ),IsOpen O ∧ q '' K⊆O ∧
      (∀p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime W p) z) ∧
      (∀p∈O,FutureTimelike H.g H.timeDirection p (W p)) ∧
      (∀m,0<h m) ∧ (∀m,q m∈O→H.g (q m) (W (q m)) ((B m).gaugedOutgoing (h m))= -1) ∧
      TrueMeasuredBoostSystem H B ∧
      let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
      let F:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
      (∀m∈K,SameOriginalMaterialObserverLegReading H B h m) ∧
      (∃δ>0,∀m∈K,∀a b:ℝ,|a|<δ→|b|<δ→MaterialRoomAt F (a,b,m)) ∧
      ∀m∈K,∀ᶠ z:(ℝ×ℝ)×X in 𝓝 (0,m),0<z.1.1→0<z.1.2→F (z.1.1,z.1.2,z.2)∈H.outside:=by
  classical
  intro X q
  obtain ⟨O,W,h,oo,cover,ws,future,hp,_,unit,system,localAx⟩:=
    every_compact_set_of_the_original_separated_bifurcation_surface_has_one_positive_observer_gauge_on_its_actual_moving_axes_with_one_all_time_true_boost_system H K kc B
  refine ⟨O,W,h,oo,cover,ws,future,hp,unit,system,?_⟩
  intro phase F
  have read:∀l∈K,SameOriginalMaterialObserverLegReading H B h l:=by
    intro l lk
    let A:=B l;let p:=q l;let e:=extChartAt STModel p
    let Y:=OriginalCornerTransversePlane A.room.axis;let Q:=A.room.actualAngularLipImmersion
    let θ:=A.room.actualDoubleAngle∘q
    let col:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
    let vc:=fun (i:Bool)(y:Y)=>mfderiv 𝓘(ℝ,Y×ℝ) STModel (A.foot i).flow (y,0) ((0,1):Y×ℝ)
    let g:=chartB (coordTensor H.g p)
    let a:=fun y:Y=>(-g (e (Q y)) (writtenTime W p (e (Q y))) (col true y))⁻¹
    let f:=fun y:Y=>(2*g (e (Q y)) (a y • col true y) (col false y))⁻¹
    have inO:q l∈O:=cover ⟨l,lk,rfl⟩
    have chart:=in_an_actual_original_double_end_room_the_same_spacetime_observer_writes_both_normalized_null_legs_as_smooth_positive_multiples_of_its_true_foot_columns A W ws
      (original_observer_pairs_strictly_negatively_with_the_actual_marked_outgoing_axis A _ (future _ inO))
    have zero:=chart.self_of_nhds
    obtain ⟨_,tz,_,smoothAngle⟩:=A.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
    have qc:Continuous q:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
    have angular:ContinuousAt A.room.actualDoubleAngle (q l):=smoothAngle.self_of_nhds.1.continuousAt
    have atq:ContinuousAt q l:=qc.continuousAt
    have θc:ContinuousAt θ l:=angular.comp atq
    have θ0:θ l=0:=tz
    have tends:Tendsto θ (𝓝 l) (𝓝 0):=θ0 ▸ θc.tendsto
    refine ⟨a,f,zero.2.2.2.2.1,zero.2.2.2.2.2.1,zero.2.2.1,zero.2.2.2.1,θ0,θc,?_⟩
    obtain ⟨O',N,_,_,no,ln,σ,points,read⟩:=A.the_selected_corner_angle_is_a_homeomorphism_onto_a_relatively_open_neighborhood_of_the_entire_separated_double_stratum_not_only_an_injective_map_into_its_projected_physical_image l.val l.property
    filter_upwards [no.mem_nhds ln,tends.eventually chart,tends.eventually (localAx l A inO)] with m hm data measured
    intro u v
    let x:N:=⟨m,hm⟩;let z:=σ.symm x
    have zr:z.val=θ m:=read x
    have idm:(σ z).val=m:=congrArg Subtype.val (σ.apply_symm_apply x)
    obtain ⟨hQ,hG,_⟩:=points z
    change q (σ z).val=Q z.val at hQ
    rw [idm,zr] at hQ
    change (σ z).val.val.germ=𝓝[A.side] (Q z.val) at hG
    rw [idm,zr] at hG
    obtain ⟨a₀,f₀⟩:=measured m hQ hG
    obtain ⟨inChart,cols,_,_,_,_,_,_,aa,ff,_⟩:=data
    have aphys:a (θ m)=(-H.g (q m) (W (q m)) (vc true (θ m)))⁻¹:=by rw [hQ];exact aa
    have fphys:f (θ m)=(2*H.g (q m) (a (θ m) • vc true (θ m)) (vc false (θ m)))⁻¹:=by rw [hQ];exact ff
    have aeq:a (θ m) • vc true (θ m)=(B m).gaugedOutgoing (h m):=by rw [aphys];exact a₀
    have feq:f (θ m) • vc false (θ m)=(B m).gaugedIncoming (h m):=by rw [fphys,aphys];exact f₀
    have cF(i:Bool):col i (θ m)=chartForward p (q m) (vc i (θ m)):=by rw [hQ];exact cols i
    let k:=(B m).gaugedOutgoing (h m);let n:=(B m).gaugedIncoming (h m)
    have fk:chartForward p (q m) k=a (θ m) • col true (θ m):=by
      rw [show k=a (θ m) • vc true (θ m) from aeq.symm]
      exact ((chartForward p (q m)).map_smul _ _).trans (congrArg (fun x:SpaceTimeModel=>a (θ m) • x) (cF true).symm)
    have fn:chartForward p (q m) n=f (θ m) • col false (θ m):=by
      rw [show n=f (θ m) • vc false (θ m) from feq.symm]
      exact ((chartForward p (q m)).map_smul _ _).trans (congrArg (fun x:SpaceTimeModel=>f (θ m) • x) (cF false).symm)
    let R : M → M × SpaceTimeModel :=fun x:M=>(x,chartBackward p x (u • (a (θ m) • col true (θ m))+v • (f (θ m) • col false (θ m))))
    have hx:q m∈e.source:=hQ.symm ▸ inChart
    have out:((q m,u • k+v • n):M×SpaceTimeModel)=R (q m):=by
      refine Prod.ext rfl ?_
      change u • k+v • n=chartBackward p (q m) (u • (a (θ m) • col true (θ m))+v • (f (θ m) • col false (θ m)))
      rw [←fk,←fn,map_add,map_smul,map_smul]
      exact congrArg₂ (fun (z z':SpaceTimeModel)=>u • z+v • z') (chartBackward_forward p (q m) hx k).symm (chartBackward_forward p (q m) hx n).symm
    change ((q m,u • k+v • n):M×SpaceTimeModel)=R (Q (θ m))
    exact out.trans (congrArg R hQ)
  refine ⟨read,?_,?_⟩
  · apply genuinely_local_four_dimensional_normal_inverses_on_a_compact_zero_section_have_one_uniform_signed_square F K kc
    intro l lk
    obtain ⟨a,b,da,db,ap,bp,angle,_,rows⟩:=read l lk
    exact a_single_original_registered_material_normal_chart_in_its_observer_gauge_has_its_four_dimensional_inverse_on_the_actual_separated_angular_body B h l a b da db ap bp angle rows
  · intro l hl
    exact the_two_independent_positive_normal_amplitudes_of_the_given_physical_observer_enter_the_original_selected_exterior_all_the_way_up_to_either_axis H B h l (read l hl)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_observer_that_produces_the_signed_physical_inverse_and_independent_positive_quadrant_keeps_both_its_native_smooth_normal_leg_readings_on_the_whole_compact_middle
