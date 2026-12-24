import C30RSeatEndsOnEitherWholeOpenInvariantOrdinaryBandOfTheOriginalMixedFiniteComponentTheActualStationaryPeriodHasLocallyConstantPhysicalAffineDilationWithoutMaterialBifurcationOriginsR5
import C30RSeatEndsTheOutgoingPhysicalReturnMultiplierOfEveryActualFixedOpenMaterialRegionIsLocallyConstantInItsOwnSeparatedTopologyR5
import C30RSeatEndsOnEveryOrdinaryMaterialOverlapTheTrueReturnOnTheCutHasExactlyTheSameDilationAsItsActualBifurcationOriginAndRecoversThatPhysicalOriginAtItsAffineFixedCoordinate
import C30RSeatEndsTheSameCommonPeriodCoversEveryMissingOriginByAnInvariantOpenOrdinaryBandWhoseActualMaximalGeneratorsEachHaveTheirTrueAdvancingAffineModelR3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open ClassificationInput Tod4
noncomputable section

/-- Effective open-cover gluing on the given component, not on any ambient
connected enlargement. No local scalar is extended across a boundary of its room. -/
private theorem scalarOnConnectedCover {X I:Type*}[TopologicalSpace X]
    (C:Set X)(conn:IsConnected C)(D:I→Set X)(op:∀i,IsOpen (D i))(sub:∀i,D i⊆C)
    (cover:∀x∈C,∃i,x∈D i)(f:∀i,D i→ℝ)(lc:∀i,IsLocallyConstant (f i))
    (same:∀i j x (hi:x∈D i)(hj:x∈D j),f i ⟨x,hi⟩=f j ⟨x,hj⟩):
    ∃a:ℝ,∀i,∀u:D i,f i u=a:=by
  classical
  choose chart owns using (fun z:C=>cover z.val z.property)
  let g:=fun z:C=>f (chart z) ⟨z.val,owns z⟩
  have agrees(i:I)(x:C)(hx:x.val∈D i):g x=f i ⟨x.val,hx⟩:=same _ i _ _ hx
  have lcG:IsLocallyConstant g:=by
    apply (IsLocallyConstant.iff_eventually_eq g).mpr
    intro x
    let i:=chart x
    let t:D i:=⟨x.val,owns x⟩
    let S:Set (D i):={z|f i z=f i t}
    have o:IsOpen (Subtype.val '' S):=(op i).isOpenMap_subtype_val S ((lc i).isOpen_fiber _)
    have h:x.val∈Subtype.val '' S:=⟨t,rfl,rfl⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually (o.mem_nhds h)] with y hy
    rcases hy with ⟨z,hz,eq⟩
    have yi:y.val∈D i:=eq ▸ z.property
    calc
      g y=f i ⟨y.val,yi⟩:=agrees i y yi
      _=f i z:=congrArg (f i) (Subtype.ext eq.symm)
      _=f i t:=hz
      _=g x:=(agrees i x t.property).symm
  letI :ConnectedSpace C:=isConnected_iff_connectedSpace.mp conn
  obtain ⟨x,hx⟩:=conn.nonempty
  let z:C:=⟨x,hx⟩
  refine ⟨g z,fun i t=>?_⟩
  let y:C:=⟨t.val,sub i t.property⟩
  exact (agrees i y t.property).symm.trans
    (lcG.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ y) (mem_univ z))

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
private theorem originalMixedLiveFuture(H:ClassificationInput (M:=M) (S:=S)) : IsOpen (chronoFuture H.g H.timeDirection H.saturatedEnd) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨q,hq,clock⟩
  exact Filter.mem_of_superset ((chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
    H.direction_continuous H.timelike_direction q).mem_nhds clock) (fun x hx=>⟨q,hq,hx⟩)

private theorem originalMixedSignNonDouble {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)} (mk:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (l:edgeOf R.sectionSet)(up:Bool)(h:l.val.point∈(if up then H.Hplus else H.Hminus)) :
    (k l).1=up ∧ l.val.point∉H.HplusClosed∩H.HminusClosed := by
  cases up
  · have op:IsOpen (chronoPast H.g H.timeDirection H.saturatedEnd):=H.horizonTimeReverse_chronoFuture ▸ originalMixedLiveFuture H.horizonTimeReverse
    have no:l.val.point∉H.HplusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    have sign:(k l).1=false:=by
      cases sh:(k l).1
      · rfl
      · exact (no ((mk l).2.1.mp sh)).elim
    exact ⟨sign,fun j=>no j.1⟩
  · have op:=originalMixedLiveFuture H
    have no:l.val.point∉H.HminusClosed:=fun j=>j.2 (op.interior_eq.symm ▸ h.2)
    exact ⟨(mk l).2.1.mpr h.1,fun j=>no j.2⟩


/-- One returned, genuinely attained half-line, recorded in the *old*
affine chart on the cut. The origin is a real affine coordinate; its
domain membership is not assumed when the spacetime did not supply it. -/
def ActualCommonPeriodPhysicalHalfRay (H:ClassificationInput (M:=M) (S:=S))
    (up:Bool)(z:M×SpaceTimeModel)(T a κ:ℝ):Prop:=
  ∃e:ℝ×ℝ,0<e.1 ∧ 0<e.2 ∧ e.2⁻¹=a ∧
    ActualAffineRead H z (H.stationaryPhase (orientedStationaryTime up T) z) e ∧
    (∀d,ActualAffineRead H z (H.stationaryPhase (orientedStationaryTime up T) z) d→d=e) ∧
    (∀u∈H.originalCenteredAffineDomain z,H.originalCenteredAffinePhase z (readLift e u)=
       phaseScale e.2 (H.stationaryPhase (orientedStationaryTime up T) (H.originalCenteredAffinePhase z u))) ∧
    let o:=e.1/(1-a);let A:=fun r:ℝ=>r-o;let D:=A ⁻¹' Ioi 0
    let v:=fun r:ℝ=>Real.log (A r)/κ
    o<0 ∧ readLift e o=o ∧ D⊆H.originalCenteredAffineDomain z ∧ SurjOn A D (Ioi 0) ∧
      SurjOn v D univ ∧ (∀r:ℝ,A (readLift e r)=a*A r) ∧
      ∀r∈D,readLift e r∈D ∧ v (readLift e r)=v r+T

/-- C30R §5, lines 2232--2261. From the single original proper degree
section, the two oriented period maps on the genuine ordinary sheets and
the true metric boost on every attained material origin determine ONE
number on the full connected mixed component, even when a part of the
corner does not exist in the ambient spacetime. The positive affine
half-line and its translated logarithmic clock belong to the same actual
maximal geodesic. No multiplier, shared rate, angular action, or supply
of artificial spacetime events occurs among the hypotheses. -/
theorem every_nontrivial_incompletely_attained_mixed_component_of_the_original_degree_section_has_one_physical_expanding_period_one_common_positive_surface_gravity_and_the_full_actual_affine_half_rays_on_both_missing_sides
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(x:SpaceModel)(xR:H.R<‖x‖):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
      IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
      (∀y:U,∀n:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 n.val↔n=b y) ∧
      (∀y:U,∀s,∀z:U,z.val=P s y.val→b z=H.originalDoubleKillingLabel s (b y)) ∧
      ∀c:edgeComponents R.sectionSet,(c.val∩U).Nonempty→(c.val\U).Nonempty→
        ∃T:ℝ,0<T ∧ (∀y∈c.val,P T y=y) ∧
          (∀y∈c.val,Relation.ReflTransGen H.OriginalSignedGeneratorReadStep ((k y).1,H.stationaryPhase T (k y).2) (k y)) ∧
          ∀B:(z:X)→H.ActualDoubleAxisMark z.val,∃a κ:ℝ,1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ Real.exp (κ*T)=a ∧
            (∀y:U,y.val∈c.val→let m:=b y;let p:=m.val.point
              H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
                H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
                H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u ∧
                2*H.g p (H.framePush T p ((B m).gaugedOutgoing u)) ((B m).gaugedIncoming u)=a) ∧
            ∃K V:Bool→Set E,c.val\U=K true∪K false ∧ Disjoint (K true) (K false) ∧ Disjoint (V true) (V false) ∧
              ∀up,IsCompact (K up) ∧ K up⊆V up ∧ IsOpen (V up) ∧ V up⊆c.val ∧
                (∀s y,y∈V up→P s y∈V up) ∧ (∀y∈V up,y.val.point∈(if up then H.Hplus else H.Hminus)) ∧
                ∀y∈V up,ActualCommonPeriodPhysicalHalfRay H up (k y).2 T a κ:=by
  classical
  intro E X
  obtain ⟨P,k,U,b,uo,cover,inv,dyn,origin,equiv,period⟩:=
    the_original_proper_degree_section_itself_supplies_a_common_positive_true_stationary_period_on_each_mixed_component_whose_material_origin_set_is_nontrivial_and_proper R
  refine ⟨P,k,U,b,uo,cover,inv,dyn,origin,equiv,?_⟩
  intro c there missing
  obtain ⟨T,tp,fix,ray,fixed⟩:=period c there missing
  refine ⟨T,tp,fix,ray,?_⟩
  intro B
  obtain ⟨i,ci⟩:=c.property
  obtain ⟨cl,_,connected⟩:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 i
  have cO:IsOpen c.val:=(show IsClopen c.val from ci ▸ cl).isOpen
  have cConn:IsConnected c.val:=ci ▸ connected.1
  let D₀:Set E:=U∩c.val
  let S₀:Set U:=(Subtype.val:U→E) ⁻¹' c.val
  let W:Set X:=b '' S₀
  have wo:IsOpen W:=dyn.originOpen S₀ (cO.preimage continuous_subtype_val)
  have fixes:∀m∈W,H.originalDoubleKillingLabel T m=m:=by
    rintro m ⟨y,hy,rfl⟩;exact fixed y hy
  let gain₀:=fun m:W=>let p:=m.val.val.point
    2*H.g p (H.framePush T p ((B m.val).gaugedOutgoing 1)) ((B m.val).gaugedIncoming 1)
  obtain ⟨lc₀,gt₀,_⟩:=
    on_every_open_pointwise_returning_region_of_actual_material_origins_the_gauge_independent_outgoing_multiplier_is_locally_constant_and_strictly_greater_than_one H x xR B T tp W wo fixes
  let tip:=fun z:D₀=>(⟨z.val,z.property.1⟩:U)
  let material:=fun z:D₀=>(⟨b (tip z),⟨tip z,z.property.2,rfl⟩⟩:W)
  have tipC:Continuous tip:=continuous_subtype_val.subtype_mk _
  have matC:Continuous material:=(dyn.continuousOrigin.comp tipC).subtype_mk _
  obtain ⟨K,V,splitK,dk,vh,dv⟩:=
    one_actual_common_period_on_the_mixed_component_pays_true_open_ordinary_neighbourhoods_of_both_missing_sign_sets_and_their_whole_material_affine_return_domains R uo cover inv dyn c T tp fix
  have rooms(u:Bool):∃g:V u→ℝ,IsLocallyConstant g ∧ (∀y,0<g y) ∧ ∀y:V u,∀v:ℝ×ℝ,
      ActualAffineRead H (k y.val).2 (H.stationaryPhase (orientedStationaryTime u T) (k y.val).2) v→g y=v.2⁻¹:=by
    obtain ⟨_,_,op,sub,stable,ordinary,_⟩:=vh u
    exact the_same_true_period_on_an_open_invariant_ordinary_sign_band_of_the_original_mixed_finite_section_has_a_locally_constant_affine_return_multiplier_in_every_actual_intrinsic_normalization
      R dyn u (V u) op stable ordinary T tp (fun y hy=>fix y (sub hy))
  choose g glc gpos gread using rooms
  have agree (u:Bool)(v:E)(hv:v∈D₀)(hw:v∈V u):
      gain₀ (material ⟨v,hv⟩)=g u ⟨v,hw⟩:=by
    let l:U:=⟨v,hv.1⟩
    let m:=b l
    have h:= (vh u).2.2.2.2.2.1 v hw
    obtain ⟨sign,ordinary⟩:=originalMixedSignNonDouble R dyn.mark v u h
    have src:H.OriginalSignedCutRayOrigin (k v).1 (k v).2 m.val:=(origin l m).mpr rfl
    obtain ⟨v',read,_,_,measured⟩:=
      the_inverse_speed_of_every_actual_ordinary_material_cut_return_agrees_with_the_forward_physical_half_pair_measurement_in_every_registered_frame R dyn.mark v ordinary m src T tp (fixed l hv.2)
    change ActualAffineRead H (k v).2 (H.stationaryPhase (if (k v).1 then T else -T) (k v).2) v' at read
    rw [sign] at read
    exact (measured (B m)).trans (gread u ⟨v,hw⟩ v' read).symm
  let D:Option Bool→Set E
    | none=>D₀
    | some u=>V u
  let value:(j:Option Bool)→D j→ℝ
    | none=>gain₀∘material
    | some u=>g u
  have openD(j:Option Bool):IsOpen (D j):=by cases j with
    | none=>exact uo.inter cO
    | some u=>exact (vh u).2.2.1
  have sub(j:Option Bool):D j⊆c.val:=by cases j with
    | none=>exact fun _ h=>h.2
    | some u=>exact (vh u).2.2.2.1
  have allPt(y:E)(hy:y∈c.val):∃j,y∈D j:=by
    by_cases h:y∈U
    · exact ⟨none,h,hy⟩
    · have w:y∈K true∪K false:=splitK ▸ (show y∈c.val\U from ⟨hy,h⟩)
      rcases w with w|w
      · exact ⟨some true,(vh true).2.1 w⟩
      · exact ⟨some false,(vh false).2.1 w⟩
  have lc(j:Option Bool):IsLocallyConstant (value j):=by cases j with
    | none=>exact (show IsLocallyConstant gain₀ from lc₀).comp_continuous matC
    | some u=>exact glc u
  have same (i j:Option Bool)(v:E)(hi:v∈D i)(hj:v∈D j):value i ⟨v,hi⟩=value j ⟨v,hj⟩:=by
    cases i with
    | none=>
      cases j with
      | none=>rfl
      | some u=>exact agree u v hi hj
    | some u=>
      cases j with
      | none=>exact (agree u v hj hi).symm
      | some w=>
        cases u <;> cases w
        · rfl
        · exact (Set.disjoint_left.mp dv hj hi).elim
        · exact (Set.disjoint_left.mp dv hi hj).elim
        · rfl
  obtain ⟨a,uniform⟩:=scalarOnConnectedCover c.val cConn D openD sub allPt value lc same
  obtain ⟨z,zc,zu⟩:=there
  let z₀:D₀:=⟨z,zu,zc⟩
  have gt:1<a:=(uniform none z₀) ▸ gt₀ (material z₀)
  let κ:=Real.log a/T
  have ka:Real.exp (κ*T)=a:=by
    change Real.exp (Real.log a/T*T)=a
    rw [div_mul_cancel₀ _ tp.ne',Real.exp_log (zero_lt_one.trans gt)]
  refine ⟨a,κ,gt,div_pos (Real.log_pos gt) tp,rfl,ka,?_,K,V,splitK,dk,dv,?_⟩
  · intro y cy
    refine ⟨fixed y cy,?_⟩
    obtain ⟨a',_,measure⟩:=
      every_materially_returned_original_corner_point_has_one_gauge_independent_physical_normal_multiplier_strictly_above_one H x xR B (b y) T tp (fixed y cy)
    have sameA:a'=a:=((measure 1 one_pos).2.2).symm.trans (uniform none ⟨y.val,y.property,cy⟩)
    exact sameA ▸ measure
  · intro u
    obtain ⟨ck,kv,op,sub',stable,side,actual⟩:=vh u
    refine ⟨ck,kv,op,sub',stable,side,?_⟩
    intro y hy
    obtain ⟨v,ad,vp,paid,unique,_,physical,models⟩:=actual y hy
    have eqA:v.2⁻¹=a:=(gread u ⟨y,hy⟩ v paid).symm.trans (uniform (some u) ⟨y,hy⟩)
    have ng:v.2⁻¹≠1:=by rw [eqA];exact gt.ne'
    have m:=models.2 ng
    dsimp only at m
    rw [eqA] at m
    simp only [gt,if_true] at m
    obtain ⟨fixO,_,_,domain,onto,ontoClock,scale,advance⟩:=m
    exact ⟨v,ad,vp,eqA,paid,unique,physical,div_neg_of_pos_of_neg ad (sub_neg.mpr gt),fixO,domain,onto,ontoClock,scale,advance⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_nontrivial_incompletely_attained_mixed_component_of_the_original_degree_section_has_one_physical_expanding_period_one_common_positive_surface_gravity_and_the_full_actual_affine_half_rays_on_both_missing_sides
