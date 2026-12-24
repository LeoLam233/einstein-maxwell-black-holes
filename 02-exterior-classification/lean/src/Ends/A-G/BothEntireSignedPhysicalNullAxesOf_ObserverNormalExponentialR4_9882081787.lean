import C30RSeatEndsTheActualCompactMarkedBodyOwnsOneObserverWhoseTwoReadingsAreUsedByItsTrueZeroSectionInverse
import C30RSeatEndsTheSameBalancedAngularClockCarriesEveryFiniteSignedAxisToASmallTrueNormalRoomAndTransportsItsEntireOpenLocalInverseR4
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- First use the true open flight and inverse near the zero section in
the given observer, including both signed axes, over the compact open
body itself. Neither flight nor local admissibility is inferred merely
from the value of the totalized exponential. -/
private theorem material_own_square_with_admitted_original_flights
    {H:ClassificationInput (M:=M) (S:=S)}
    (K:TopologicalSpace.Opens ↥H.originalPhysicalSeparatedDoubleSurface)(kc:IsCompact (K:Set ↥H.originalPhysicalSeparatedDoubleSurface))
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(read:∀m∈K,SameOriginalMaterialObserverLegReading H A h m):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let C:=↥K;let q:=fun x:X=>x.val.point
    let phase:=originalCornerNormalPhase q (fun x=>(A x).gaugedOutgoing (h x)) (fun x=>(A x).gaugedIncoming (h x))
    let F:=fun z:ℝ×ℝ×C=>H.actualExpBase (phase z.2.2.val z.1 z.2.1)
    ∃d>0,∀u v:ℝ,∀m:C,|u|<d→|v|<d→MaterialRoomAt F (u,v,m) ∧ ∃g,H.Flight 1 (phase m.val u v) g:=by
  classical
  intro X C q phase F
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp kc
  let W:=ℝ×ℝ×C
  let ip:=fun z:W=>(z.1,z.2.1,z.2.2.val)
  have ie:Topology.IsOpenEmbedding ip:=Topology.IsOpenEmbedding.id.prodMap (Topology.IsOpenEmbedding.id.prodMap K.isOpen.isOpenEmbedding_subtypeVal)
  let F₀:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
  let good:Set W:={z|MaterialRoomAt F z ∧ ∃g,H.Flight 1 (phase z.2.2.val z.1 z.2.1) g}
  have central(m:C):(0,0,m)∈interior good:=by
    let z:W:=(0,0,m)
    let B:=A m.val;let p:=q m.val
    let Y:=OriginalCornerTransversePlane B.room.axis
    let η:=B.room.actualDoubleAngle∘q
    obtain ⟨α,β,sa,sb,ap,bp,ct,ηc,frame⟩:=read m.val m.property
    have center:MaterialRoomAt F₀ (ip z):=
      a_single_original_registered_material_normal_chart_in_its_observer_gauge_has_its_four_dimensional_inverse_on_the_actual_separated_angular_body A h m.val α β sa sb ap bp ct frame
    obtain ⟨G,gs,gr⟩:=center
    obtain ⟨B₀,bs,ipB⟩:=ie.isLocalHomeomorph z
    have root:MaterialRoomAt F z:=by
      refine ⟨B₀.trans G,⟨bs,?_⟩,?_⟩
      · change B₀ z∈G.source
        exact (congrFun ipB z) ▸ gs
      · filter_upwards [(ie.continuous.tendsto z).eventually gr] with y hy
        change F₀ (ip y)=G (B₀ y)
        have hy' : F₀ (ip y) = G (ip y) := hy
        exact hy'.trans (congrArg G (congrFun ipB y))
    let loc:=fun t:W=>(t.1,t.2.1,η t.2.2.val)
    have mc:Continuous (fun t:W=>t.2.2.val):=continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have lc:ContinuousAt loc z:=continuousAt_fst.prodMk ((continuousAt_fst.comp continuousAt_snd).prodMk (ContinuousAt.comp (x:=z) (f:=fun t:W=>t.2.2.val) (g:=η) ηc mc.continuousAt))
    have atzero:loc z=(0:ℝ×ℝ×Y):=Prod.ext rfl (Prod.ext rfl ct)
    have tend:Tendsto loc (𝓝 z) (𝓝 (0:ℝ×ℝ×Y)):=atzero ▸ lc.tendsto
    obtain ⟨_,_,_,flight,_,_,_,_,_,_,_,_⟩:=
      B.the_actual_registered_two_normal_foot_exponential_has_its_own_full_smooth_inverse_at_every_nearby_angle_for_any_smooth_positive_choices_of_the_two_gauges.self_of_nhds α β sa sb ap bp
    obtain ⟨V,inside,eq⟩:=root
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [V.open_source.mem_nhds inside,eventually_eventually_nhds.mpr eq,tend.eventually flight,(mc.tendsto z).eventually frame] with y ys yr fy ry
    refine ⟨⟨V,ys,yr⟩,?_⟩
    change ∃g,H.Flight 1 (phase y.2.2.val y.1 y.2.1) g
    exact (Eq.mpr (congrArg (fun w => ∃g,H.Flight 1 w g) (ry y.1 y.2.1)) fy.1)
  let pack:=fun z:(ℝ×ℝ)×C=>(z.1.1,z.1.2,z.2)
  have pc:Continuous pack:=(continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have covers:({(0:ℝ×ℝ)}:Set _)×ˢ(univ:Set C)⊆pack ⁻¹' interior good:=by
    rintro ⟨z,m⟩ ⟨hz,_⟩;have h0:z=0:=hz;subst z;exact central m
  obtain ⟨D,U,do_,_,zD,all,box⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ (isOpen_interior.preimage pc) covers
  obtain ⟨d,dp,ball⟩:=Metric.mem_nhds_iff.mp (do_.mem_nhds (zD (mem_singleton (0:ℝ×ℝ))))
  refine ⟨d,dp,?_⟩
  intro u v m hu hv
  have uv:(u,v)∈Metric.ball (0:ℝ×ℝ) d:=by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simpa only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero] using And.intro hu hv
  have inside : ((u,v),m)∈pack ⁻¹' interior good := box (show ((u,v),m)∈D×ˢU from ⟨ball uv,all (mem_univ m)⟩)
  exact (show (u,v,m)∈good from interior_subset (show (u,v,m)∈interior good from inside))

/-- In the single gauge and the very same balanced clock already attached
to this material component, every finite point of either WHOLE signed
axis has the unaltered four-dimensional physical Exp as a local inverse
chart, and every point of one open signed neighbourhood of it has an
actual unit-time flight.  This allows an ordinary cut at nonzero affine
distance from the bifurcation body to be read in the original chart.
There is no fixed-angle-period, new clock, second observer, arbitrary-
flight smoothness axiom or assumption of a uniform affine normal radius. -/
theorem the_actual_ordered_logarithmic_room_of_the_same_physical_component_carries_its_true_four_dimensional_inverse_and_open_geodesic_flights_along_the_entire_finite_signed_axes
    (H:ClassificationInput (M:=M) (S:=S))
    (K:TopologicalSpace.Opens ↥H.originalPhysicalSeparatedDoubleSurface)(kc:IsCompact (K:Set ↥H.originalPhysicalSeparatedDoubleSurface))
    (inv:∀s m,m∈K→H.originalDoubleKillingLabel s m∈K)
    (A:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(hp:∀m,0<h m)(read:∀m∈K,SameOriginalMaterialObserverLegReading H A h m)
    (w:↥K→ℝ)(wc:Continuous w)(E:(ℝ×↥K)≃ₜ(ℝ×↥K))(τ:ℝ×↥K→ℝ):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let C:=↥K;let P:=H.originalDoubleKillingLabel;let q:=fun m:X=>m.val.point
    let PC:=fun (s:ℝ)(m:C)=>(⟨P s m.val,inv s m.val m.property⟩:C)
    let k:=fun y:X=>(A y).gaugedOutgoing (h y);let n:=fun y:X=>(A y).gaugedIncoming (h y)
    let a:=fun (s:ℝ)(m:C)=>2*H.g (q (P s m.val)) (H.framePush s (q m.val) (k m.val)) (n (P s m.val))
    let phase:=originalCornerNormalPhase q k n
    let F:=fun z:ℝ×ℝ×C=>H.actualExpBase (phase z.2.2.val z.1 z.2.1)
    (∀s m,E (s,m)=(Real.log (a s m)+w m-w (PC s m),PC s m))→
    (∀l m,(E.symm (l,m)).1=τ (l,m))→
    (∃L>0,∀l v:ℝ,∀m:C,l≤v→0≤τ (v,m)-τ (l,m) ∧ τ (v,m)-τ (l,m)≤L*(v-l))→
    ∀u v:ℝ,u*v=0→∀m:C,MaterialRoomAt F (u,v,m) ∧ ∀ᶠ z in 𝓝 (u,v,m),∃g,H.Flight 1 (phase z.2.2.val z.1 z.2.1) g:=by
  classical
  intro X C P q PC k n a phase F fwd back lim
  letI :CompactSpace C:=isCompact_iff_compactSpace.mp kc
  obtain ⟨joint,pz,pg,_⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  have pc(s:ℝ):Continuous (PC s):=((joint.comp (continuous_const.prodMk continuous_subtype_val))).subtype_mk _
  have zero(m:C):PC 0 m=m:=Subtype.ext (pz m.val)
  have group(t s:ℝ)(m:C):PC (t+s) m=PC t (PC s m):=Subtype.ext (pg s t m.val)
  obtain ⟨_,gain,az,ag,_,carry,_⟩:=(every_chosen_physical_registration_has_its_true_all_time_normal_system H A) h hp
  obtain ⟨ac,grows⟩:=
    a_common_strictly_increasing_inverse_log_clock_on_a_compact_moving_angular_body_controls_the_same_original_positive_gain_uniformly PC a w E τ wc pc zero (fun m=>az m.val) (fun s m=>(gain s m.val).1) fwd back lim
  have ct(s:ℝ):Continuous (H.flow.eval s):=H.flow_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  let Φ (s:ℝ) : M ≃ₜ M :=
    { toFun := H.flow.eval s
      invFun := H.flow.eval (-s)
      left_inv := fun y => by rw [←H.flow.add,neg_add_cancel,H.flow.zero]
      right_inv := fun y => by rw [←H.flow.add,add_neg_cancel,H.flow.zero]
      continuous_toFun := ct s
      continuous_invFun := ct (-s) }
  let Fly:=fun z:ℝ×ℝ×C=>∃g,H.Flight 1 (phase z.2.2.val z.1 z.2.1) g
  obtain ⟨d,dp,start⟩:=material_own_square_with_admitted_original_flights K kc A h read
  apply real_reciprocal_stationary_motion_propagates_the_actual_normal_coordinate_inverse_and_open_flight_domain_from_a_uniform_zero_square_to_every_finite_point_of_either_axis PC a Φ F Fly pc ac zero group (fun m=>az m.val) (fun s m=>(gain s m.val).1) (fun t s m=>ag t s m.val) _ _ d dp start
  · intro L
    obtain ⟨T,pt,g⟩:=grows L
    exact ⟨T,pt,g T le_rfl⟩
  · intro s z hz
    obtain ⟨g,hg⟩:=hz
    obtain ⟨flight,eq⟩:=carry s z.2.2.val z.1 z.2.1 g hg
    exact ⟨⟨_,flight⟩,eq⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_ordered_logarithmic_room_of_the_same_physical_component_carries_its_true_four_dimensional_inverse_and_open_geodesic_flights_along_the_entire_finite_signed_axes
