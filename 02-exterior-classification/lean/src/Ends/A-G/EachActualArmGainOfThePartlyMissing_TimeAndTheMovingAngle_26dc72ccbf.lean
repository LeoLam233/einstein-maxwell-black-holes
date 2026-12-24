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
theorem the_actual_named_arm_of_the_original_partly_missing_end_owns_its_jointly_smooth_positive_normal_gain_in_its_very_own_immersed_physical_angle_with_the_original_two_flights
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×E₀))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→P s y∈C)(T a:ℝ)(hk:0<Real.log a/T)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K:Set ↥C)(Uread:↥C→Set ↥C)(write:↥C→Ω×↥C→M)
    (reg:ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b up C inv T a B h K Uread write):
    let κ:=Real.log a/T
    let χ:=fun (s:ℝ)(y:C)=>(⟨P (orientedStationaryTime up s) y.val,inv _ _ y.property⟩:C)
    ∃ch:ChartedSpace Ω C,letI:ChartedSpace Ω C:=ch
    let I:=𝓘(ℝ,Ω);let Z:=RModel.prod I;let q:=fun y:C=>y.val.val.point
    IsManifold I ∞ C ∧ ContMDiff I STModel ∞ q ∧
    (∀y:C,∀l:Ω,l≠0→0<H.actualOrdinarySectionForm q y l l) ∧
    ContMDiff Z I ∞ (fun z:ℝ×C=>χ z.1 z.2) ∧
    ∃v:C→ℝ,ContMDiff I RModel ∞ v ∧ (∀y,0<v y) ∧
    ContMDiff Z RModel ∞ (fun z:ℝ×C=>(if up then Real.exp (κ*z.1) else (Real.exp (κ*z.1))⁻¹)*v z.2/v (χ z.1 z.2)) ∧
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
  let I:=𝓘(ℝ,Ω);let Z:=RModel.prod I
  obtain ⟨base,aff,vsmooth,metric,normal,gauge,hs,hq,_⟩:=geom
  have feet : ContMDiff I STModel ∞ (fun y:C=>y.val.val.point) :=by
    let h₀:=fun y:C=>(Real.log ((Bt T y).1/(a-1))+w y)/κ
    have eq:(fun y:C=>V (h₀ y,y))=(fun y:C=>y.val.val.point):=funext hq
    rw [←eq];exact vsmooth.comp (hs.prodMk contMDiff_id)
  have r:ContMDiff Z RModel ∞ (fun z:ℝ×C=>Real.exp (κ*z.1)):=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_fst)
  have value:ContMDiff Z RModel ∞ (fun z:ℝ×C=>if up then Real.exp (κ*z.1) else (Real.exp (κ*z.1))⁻¹):=by
    cases up
    · exact r.inv₀ fun z=>Real.exp_ne_zero _
    · exact r
  refine ⟨ch,man,feet,base.2.2.2,moves,v,vs,vp,?_,?_⟩
  · exact (value.mul (vs.comp contMDiff_snd)).div₀ (vs.comp moves) (fun z=>(vp _).ne')
  intro s i j y hy hy'
  rw [←wname] at hy hy'
  have t:=moving_the_stationary_time_of_an_arbitrary_actual_registered_arm_chart_moves_the_genuine_open_normal_flight_with_its_own_calibrated_reciprocal_multiplier_above_the_moved_angle H J κ T hk D up s (orientedStationaryTime up s) χ moves v vs.continuous vp (physical s) i j y hy hy'
  rw [←xname]
  exact t
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_named_arm_of_the_original_partly_missing_end_owns_its_jointly_smooth_positive_normal_gain_in_its_very_own_immersed_physical_angle_with_the_original_two_flights
