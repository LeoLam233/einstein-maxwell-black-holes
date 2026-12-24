import C30RSeatEndsTheOriginalFourDimensionalReadersOfAGenuineArmRemainTheVerySameChosenZeroTimePhysicalExponentialAndAngularRoomsWhenTheComponentIsGluedR2
import C30RSeatEndsEveryChosenRoomOfAnOriginalSignedArmTransportsItsActualPhysicalExponentialWithTheFullTrueStationaryActionAndTheReciprocalCorrectedNormalMultiplierAtAMovingAngleR4
import C30RSeatEndsEveryActualPositiveArmReaderLyingInTheOriginalDOCIsAGenuineUnitNormalFlightAndIsStationaryEquivariantForAllTimesFromItsOwnFootR3
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "E₀" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E₀ M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- The time-dependent action on the very same named arm readers which
were glued. In particular the stationary translation of the open physical
wedge is deduced from the printed actual V/N and its geodesic, not an
extra chart-covariance field at the source of the global count. -/
theorem on_the_same_selected_named_arm_of_the_original_partly_missing_section_the_full_stationary_normal_action_and_positive_reciprocal_normal_gain_come_from_the_very_same_actual_time_flow
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×E₀))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→P s y∈C)(T a:ℝ)(hk:0<Real.log a/T)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K:Set ↥C)(Uread:↥C→Set ↥C)(write:↥C→Ω×↥C→M)
    (reg:ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b up C inv T a B h K Uread write):
    let κ:=Real.log a/T
    let χ:=fun (s:ℝ)(y:C)=>(⟨P (orientedStationaryTime up s) y.val,inv _ _ y.property⟩:C)
    ∃v:C→ℝ,Continuous v ∧ (∀y,0<v y) ∧
    ∀s:ℝ,∀i j y:C,y∈Uread i→χ s y∈Uread j→∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→
      H.flow.eval (orientedStationaryTime up s) (write i z)=
        write j (let g:=(if up then Real.exp (κ*s) else (Real.exp (κ*s))⁻¹)*v z.2/v (χ s z.2)
                 ((g*z.1.1,z.1.2/g),χ s z.2)):=by
  classical
  intro κ χ
  obtain ⟨ch,man,obs,Bt,w,N,pv,cost,moves,geom,own,corr,views,chart⟩:=reg
  letI :ChartedSpace Ω C:=ch
  letI :IsManifold 𝓘(ℝ,Ω) ∞ C:=man
  let Q:=if up then H else H.horizonTimeReverse
  let L₀:=fun y:C=>(y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (k y.val).2.2 (obs y.val.val.point))
  let V:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L₀ u.2) (Real.exp (κ*u.1-w u.2)-(Bt T u.2).1/(a-1))).1
  let J:=fun (r:ℝ)(u:ℝ×C)=>Q.actualExpBase (V u,r • N u)
  obtain ⟨D,L,v,lc,ld,vs,vp,off,mid,wname,xname,_⟩:=views
  have motion:∀s w,H.stationaryPhase (orientedStationaryTime up s) (V w,N w)=(V (w.1+s,χ s w.2),N (w.1+s,χ s w.2)):=geom.2.2.2.2.2.2.2.2
  have physical(s:ℝ)(i:C)(z:E₀)(oz:z∈(D i).O)(a':0<z 0)(b':0<z 1):
      J (κ*z 0*z 1/2) (Real.log (z 0)/κ+s,χ s ((chartAt Ω i).symm (z 2,z 3)))=
        H.flow.eval (orientedStationaryTime up s) (actualArmSpacetimeRead J κ i z):=by
    have ex:actualArmSpacetimeRead J κ i z∈H.outside:=((D i).raw z oz a' b').2.1
    let u:ℝ×C:=(Real.log (z 0)/κ,(chartAt Ω i).symm (z 2,z 3))
    let r:=κ*z 0*z 1/2
    exact (the_same_real_positive_exterior_arm_flight_is_never_a_default_exponential_and_commutes_with_every_original_stationary_time H up χ V N pv motion r u ex).2 s
  refine ⟨v,vs.continuous,vp,?_⟩
  intro s i j y hy hy'
  rw [←wname] at hy hy'
  have t:=moving_the_stationary_time_of_an_arbitrary_actual_registered_arm_chart_moves_the_genuine_open_normal_flight_with_its_own_calibrated_reciprocal_multiplier_above_the_moved_angle H J κ T hk D up s (orientedStationaryTime up s) χ moves v vs.continuous vp (physical s) i j y hy hy'
  rw [←xname]
  exact t
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.on_the_same_selected_named_arm_of_the_original_partly_missing_section_the_full_stationary_normal_action_and_positive_reciprocal_normal_gain_come_from_the_very_same_actual_time_flow
