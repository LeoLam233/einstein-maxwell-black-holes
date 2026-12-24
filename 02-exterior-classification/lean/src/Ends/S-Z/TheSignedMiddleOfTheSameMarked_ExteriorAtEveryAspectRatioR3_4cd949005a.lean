import C30RSeatEndsTheActualCompactMarkedBodyOwnsOneObserverWhoseTwoReadingsAreUsedByItsTrueZeroSectionInverse
import C30RSeatEndsEveryPositiveDoubleRayEntersTheSamePhysicalExterior
open Filter Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- Both signs range independently down to zero. The material normal
coordinates are those of the SAME chosen observer used to normalize
the two transition legs. No bound on their logarithmic ratio is used. -/
theorem the_two_independent_positive_normal_amplitudes_of_the_given_physical_observer_enter_the_original_selected_exterior_all_the_way_up_to_either_axis
    (H:ClassificationInput (M:=M) (S:=S))(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(l:H.originalPhysicalSeparatedDoubleSurface)
    (r:SameOriginalMaterialObserverLegReading H B h l):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
    let P:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
    ∀ᶠ z:(ℝ×ℝ)×X in 𝓝 (0,l),0<z.1.1→0<z.1.2→H.actualExpBase (P z.2 z.1.1 z.1.2)∈H.outside:=by
  intro X q P
  let A:=B l;let Y:=OriginalCornerTransversePlane A.room.axis
  let η:=A.room.actualDoubleAngle∘q
  obtain ⟨a,b,da,db,ap,bp,θ0,dθ,rows⟩:=r
  let L:=(ℝ×ℝ)×X;let p:L:=(0,l)
  let θ:=fun z:L=>η z.2
  have θc:ContinuousAt θ p:=ContinuousAt.comp (g:=η) (f:=(Prod.snd:L→X)) dθ continuousAt_snd
  have θz:θ p=0:=θ0
  have qa:ContinuousAt a (θ p):=θz.symm ▸ da.continuousAt
  have qb:ContinuousAt b (θ p):=θz.symm ▸ db.continuousAt
  let g:=fun z:L=>(z.1.1*a (θ z),z.1.2*b (θ z),θ z)
  have g0:g p=0:=by change ((0:ℝ)*_,(0:ℝ)*_,θ p)=_;rw [zero_mul,zero_mul,θz];rfl
  have gg:ContinuousAt g p:=((continuousAt_fst.fst.mul (qa.comp θc)).prodMk ((continuousAt_fst.snd.mul (qb.comp θc)).prodMk θc))
  have gt:Tendsto g (𝓝 p) (𝓝 0):=g0 ▸ gg.tendsto
  have ta:Tendsto θ (𝓝 p) (𝓝 0):=θz ▸ θc.tendsto
  have ag:∀ᶠ z:L in 𝓝 p,0<a (θ z):=ta.eventually (da.continuousAt.tendsto.eventually (Ioi_mem_nhds ap))
  have bg:∀ᶠ z:L in 𝓝 p,0<b (θ z):=ta.eventually (db.continuousAt.tendsto.eventually (Ioi_mem_nhds bp))
  have snd:Tendsto (Prod.snd:L→X) (𝓝 p) (𝓝 l):=continuous_snd.continuousAt
  have wedge:=every_nearby_positive_pair_of_real_outward_affine_readings_enters_the_actual_selected_physical_wedge_in_the_original_two_normal_exponential A
  filter_upwards [gt.eventually wedge.2,snd.eventually rows,ag,bg] with z inside rz aa bb
  intro u v
  have entry:=A.inside (inside (mul_pos u aa) (mul_pos v bb))
  change H.actualExpBase (originalCornerNormalPhase q _ _ z.2 z.1.1 z.1.2)∈H.outside
  rw [rz z.1.1 z.1.2]
  let t:Y:=θ z
  let q₀:=A.room.actualAngularLipImmersion t
  let col:=fun (i:Bool)=>fderiv ℝ ((extChartAt STModel (q l))∘(A.foot i).flow) (t,(0:ℝ)) (((0:Y),(1:ℝ)):Y×ℝ)
  let read:=fun v:SpaceTimeModel=>H.actualExpBase (q₀,chartBackward (q l) q₀ v)
  change read (z.1.1 • (a t • col true)+z.1.2 • (b t • col false))∈H.outside
  have e:read ((z.1.1*a t) • col true+(z.1.2*b t) • col false)∈H.outside:=entry
  rw [smul_smul,smul_smul]
  exact e

theorem the_one_original_compact_material_middle_uses_a_single_observer_for_its_uniform_signed_inverse_and_for_all_independent_positive_outward_readings_in_the_true_exterior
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
  constructor
  · apply genuinely_local_four_dimensional_normal_inverses_on_a_compact_zero_section_have_one_uniform_signed_square F K kc
    intro l lk
    obtain ⟨a,b,da,db,ap,bp,angle,_,rows⟩:=read l lk
    exact a_single_original_registered_material_normal_chart_in_its_observer_gauge_has_its_four_dimensional_inverse_on_the_actual_separated_angular_body B h l a b da db ap bp angle rows
  · intro l hl
    exact the_two_independent_positive_normal_amplitudes_of_the_given_physical_observer_enter_the_original_selected_exterior_all_the_way_up_to_either_axis H B h l (read l hl)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_one_original_compact_material_middle_uses_a_single_observer_for_its_uniform_signed_inverse_and_for_all_independent_positive_outward_readings_in_the_true_exterior
