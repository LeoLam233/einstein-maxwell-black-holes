import C30RSeatEndsTheActualStationaryTimeCarriesEveryFixedCompletedArmFlightToTheMovingOriginalAngularRoomWithTheExactTwoNormalBoostAndTheSamePhysicalEndpointR2
import C30RSeatEndsTheLocalNormalExponentialWritersOnOneActualPhysicalArmFormOneOriginalPositiveQuadrantAtlasAtEveryPairOfAngularLabelsOfItsSingleGlobalMaterialGaussianR4
import C30RSeatEndsTheGenuineTwoSidedStationaryBoostAboveTheMovingOriginalAngleIsConjugatedByTheActualSeamGaugeWithOneReciprocalPairOfNormalFactorsR3
open Set Filter Metric Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification WedgeEdge ClassificationInput GeodesicPath Tod4 Tod3.RestHarmonic
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
theorem moving_the_stationary_time_of_an_arbitrary_actual_registered_arm_chart_moves_the_genuine_open_normal_flight_with_its_own_calibrated_reciprocal_multiplier_above_the_moved_angle
    (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(hk:0<κ)(B:∀i:C,ActualNativeGaussianFermiWriter H J κ T i)
    (up:Bool)(τ τphys:ℝ)(P:ℝ→C→C)(smooth:ContMDiff (RModel.prod 𝓘(ℝ,Ω)) 𝓘(ℝ,Ω) ∞ (fun z:ℝ×C=>P z.1 z.2))
    (v:C→ℝ)(vs:Continuous v)(vp:∀y,0<v y)
    (action:∀i:C,∀z∈(B i).O,0<z 0→0<z 1→
      J (κ*z 0*z 1/2) (Real.log (z 0)/κ+τ,P τ ((chartAt Ω i).symm (z 2,z 3)))=
        H.flow.eval τphys (actualArmSpacetimeRead J κ i z)):
    let U:=fun i=>nativeArmAngularFootroom i (((B i).O:Set E)∩(B i).U)
    let I:=fun (i:C)(z:Ω×C)=>actualArmSpacetimeRead J κ i ((B i).e (nativeArmNormalCoord i z))
    let X:=fun (i:C)(z:Ω×C)=>I i (actualOrientedArmNormalPair up v z)
    ∀i j y,y∈U i→P τ y∈U j→∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→
      H.flow.eval τphys (X i z)=X j (originalCalibratedArmMove up κ τ P v z):=by
  intro U I X i j y hi hj
  let D:=B i;let E':=B j;let s:=nativeArmNormalCoord i (0,y);let φ:=originalGaussianMovingArmChange κ τ P i j
  obtain ⟨si0,si1,sAng⟩:=nativeArmNormalCoord_values i ((0:Ω),y)
  have ang:(s 2,s 3)=chartAt Ω i y:=sAng
  have ci:(s 2,s 3)∈(chartAt Ω i).target:=ang.symm ▸ (chartAt Ω i).map_source hi.1
  have sj:P τ ((chartAt Ω i).symm (s 2,s 3))∈(chartAt Ω j).source:=by rw [ang,(chartAt Ω i).left_inv hi.1];exact hj.1
  have idφ:φ s=nativeArmNormalCoord j (0,P τ y):=by
    have q:=nativeArmNormalCoord_stationary_relabelling_at_the_actual_time κ τ P i j ((0:Ω),y) hi.1
    refine q.trans (congrArg (nativeArmNormalCoord j) ?_)
    change ((Real.exp (κ*τ)*(0:ℝ),(0:ℝ)/Real.exp (κ*τ)),P τ y)=(((0:ℝ),(0:ℝ)),P τ y)
    rw [mul_zero,zero_div]
  have ds:∀w∈D.U,(actualCornerFootPart w,actualCornerTwoNormalPart w)∈D.A.domain:=fun w hw=>(D.properties w hw).1
  have ds':∀w∈E'.U,(actualCornerFootPart w,actualCornerTwoNormalPart w)∈E'.A.domain:=fun w hw=>(E'.properties w hw).1
  have sv : φ s ∈ E'.O:=by rw [idφ]; exact hj.2.1
  have db : (actualCornerFootPart (φ s),actualCornerTwoNormalPart (φ s))∈E'.A.domain:=by rw [idφ]; exact ds' _ hj.2.2
  have path:∀ᶠ z:E in 𝓝 s,0<z 0→0<z 1→∀t∈Ioc (0:ℝ) 1,
      0<(D.A.unitArc (actualCornerFootPart z,actualCornerTwoNormalPart z) t).1 0 ∧ 0<(D.A.unitArc (actualCornerFootPart z,actualCornerTwoNormalPart z) t).1 1:=by
    filter_upwards [D.U.isOpen.mem_nhds hi.2.2] with z hz
    intro a b t ht
    have v:=((D.properties z hz).2.2 a b).2.2.2.2 t ht
    exact ⟨v.2.1,v.2.2.1⟩
  obtain ⟨_,_,_,_,_,_,symD⟩:=D.form
  obtain ⟨_,_,_,_,_,_,symE⟩:=E'.form
  have Q:=the_actual_stationary_action_in_the_original_open_positive_arm_carries_its_simultaneous_normal_geodesic_to_the_exact_boosted_flight_above_the_moved_genuine_angular_label H κ τ τphys hk P smooth J i j D.G D.F E'.G E'.F D.O E'.O D.O.isOpen E'.O.isOpen D.differentiable E'.differentiable D.negative E'.negative symD symE _ _ D.A E'.A
    (fun z hz a b=>⟨(D.raw z hz a b).1,(D.raw z hz a b).2.2⟩)
    (fun z hz a b=>⟨(E'.raw z hz a b).1,(E'.raw z hz a b).2.2⟩)
    (action i) s si0 si1 hi.2.1 sv ci sj (ds _ hi.2.2) db path
  have hit:∀ᶠ z:Ω×C in 𝓝 (0,y),z.2∈(chartAt Ω i).source:=continuous_snd.continuousAt ((chartAt Ω i).open_source.mem_nhds hi.1)
  have localQ:=(nativeArmNormalCoord_continuousAt i (0,y) hi.1).tendsto.eventually Q

  have raw:∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→H.flow.eval τphys (I i z)=I j (nativeMovingArmParameter κ τ P z):=by
    filter_upwards [localQ,hit] with z eq zi
    intro a b
    obtain ⟨pa,pb,_⟩:=nativeArmNormalCoord_values i z
    have qe:=(eq (pa.symm ▸ a) (pb.symm ▸ b)).2
    rw [nativeArmNormalCoord_stationary_relabelling_at_the_actual_time κ τ P i j z zi,←D.exactFlight,←E'.exactFlight] at qe
    exact qe
  obtain ⟨zt,ct⟩:=actualOrientedArmNormalPair_zero_and_continuity up v y vs.continuousAt (vp y)
  have tr:Tendsto (actualOrientedArmNormalPair up v) (𝓝 (0,y)) (𝓝 (0,y)):=by simpa only [zt] using ct.tendsto
  filter_upwards [tr.eventually raw] with z paid
  intro a b
  have positive:0<(actualOrientedArmNormalPair up v z).1.1 ∧ 0<(actualOrientedArmNormalPair up v z).1.2:=by
    cases up <;> simp [actualOrientedArmNormalPair,mul_pos a (vp z.2),mul_pos b (inv_pos.mpr (vp z.2))]
  have m:=paid positive.1 positive.2
  rw [(the_calibrated_future_and_past_original_arm_normals_transform_by_one_actual_positive_scalar_and_its_inverse_at_the_moving_label up κ τ P v vp z).2] at m
  exact m
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.moving_the_stationary_time_of_an_arbitrary_actual_registered_arm_chart_moves_the_genuine_open_normal_flight_with_its_own_calibrated_reciprocal_multiplier_above_the_moved_angle
