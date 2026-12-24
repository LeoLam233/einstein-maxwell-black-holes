import C30RSeatEndsTheSamePeriodicOriginalFiniteOrdinaryMarkOwnsAnExhaustiveMaterialSectionInItsInvariantProductRadiusAndActualScreenAndEveryPositiveEventIsTheTrueIntegerTranslateOfItsFixedNormalFlightR3
import C30RSeatEndsTheOriginalFourDimensionalReadersOfAGenuineArmRemainTheVerySameChosenZeroTimePhysicalExponentialAndAngularRoomsWhenTheComponentIsGluedR2
import C30RSeatEndsTheOldPositiveGaussianQuadrantOnAnOriginalPeriodicArmReachesTheActualDOCAlongThePositiveRadiusAtEveryFiniteTimeOfThatSameMaterialAngleR3
import C30RSeatEndsTheActualFiniteGaussianAxisOfANamedMissingSideHasTheUniqueSmoothHeightOfTheOriginalSpacelikeSectionInItsOwnSignedPhysicalRoomR3
import C30RSeatEndsTheGenuineFullRankGaussianRoomAtEveryFiniteOrdinaryAxisMarkHasExactlyItsOwnPositiveOriginalExteriorHalfAsSoonAsItsMaterialRadialRayEntersR2
import C30RSeatEndsTheSameFiniteAxisClockRootAndItsActualSignedGaussianInverseExhaustEveryNearbyExteriorSectionEventAtItsOriginalAngleWithArbitrarilySmallPositiveOldNormalRadiusR3
import C30RSeatEndsTheVerySameNamedSignedArmOfTheMarkedOriginalComponentOwnsItsActualSmoothStationaryScaleAndAllItsPhysicalFlightsWithoutAnyFurtherCovarianceHypothesisR3
import TOD6_OTHER_END_ACTUAL_AT_ONE_SELECTED_ORIGINAL_SEPARATED_LABEL_ANY_TWO_REAL_OPEN_SIDE_REPRESENTATIVES_HAVE_IDENTICAL_CLOSURES_ON_A_SINGLE_UNRESTRICTED_SPACETIME_NEIGHBORHOOD_R2
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "E₀" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E₀ M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def ActualNamedPositiveProductRadiusCutWithItsLiteralRegisteredReaders
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×E₀))(U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→P s y∈C)(T a:ℝ)
    (D:↥C→Set ↥C)(write:↥C→Ω×↥C→M):Prop:=
    ∃ch:ChartedSpace Ω C,letI:=ch
    ∃man:IsManifold 𝓘(ℝ,Ω) ∞ C,letI:=man
    ∃(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(t₀:C→ℝ),
    let I:=𝓘(ℝ,Ω);let Z:=RModel.prod I;let κ:=Real.log a/T
    ∃(pack:∀i:C,ActualNativeGaussianFermiWriter H J κ T i)(v:C→ℝ),
      ContMDiff I RModel ∞ v ∧ (∀y,0<v y) ∧
      (∀i,D i=nativeArmAngularFootroom i (((pack i).O:Set E₀)∩(pack i).U)) ∧
      (∀i z,write i z=actualArmSpacetimeRead J κ i ((pack i).e (nativeArmNormalCoord i (actualOrientedArmNormalPair up v z)))) ∧
      ContMDiff Z STModel ∞ V ∧ ContMDiff I RModel ∞ t₀ ∧ (∀t y,ActualRegularLogGaussianPrice H V J κ t y) ∧
      (∀z,J 0 z=V z) ∧ (∀r t y,J r (t,y)∈H.outside→J r (t+T,y)=H.flow.eval (orientedStationaryTime up T) (J r (t,y))) ∧
      (∀t y,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 ((0:ℝ),(t,y)),J z.1 z.2∈H.outside↔0<z.1) ∧
      ∀y:C,V (t₀ y,y)=y.val.val.point ∧
        ActualMaterialProductExhaustionAtAnOrdinaryFiniteMark H R.sectionSet V J κ T (orientedStationaryTime up T) (t₀ y) y (pack y)

theorem each_actual_registered_ordinary_patch_of_the_partly_missing_original_component_exhausts_the_same_sections_finite_edge_by_its_own_positive_normal_product_and_registered_angular_label_with_the_literal_integer_stationary_flight
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×E₀))(U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→P s y∈C)(T a:ℝ)
    (tp:0<T)(kp:0<Real.log a/T)
    (ordinary:∀y∈C,y.val.point∈(if up then H.Hplus else H.Hminus))
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K:Set ↥C)(D:↥C→Set ↥C)(write:↥C→Ω×↥C→M)
    (reg:ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b up C inv T a B h K D write):
    ActualNamedPositiveProductRadiusCutWithItsLiteralRegisteredReaders R P k U b up C inv T a D write:=by
  classical
  obtain ⟨ch,man,obs,Bt,w,N,pv,cost,moves,geom,own,corr,views,chart⟩:=reg
  letI :ChartedSpace Ω C:=ch
  letI :IsManifold 𝓘(ℝ,Ω) ∞ C:=man
  let Q:=if up then H else H.horizonTimeReverse
  let L₀:=fun y:C=>(y.val.val.point,horizonObserverNormalize (Q.g y.val.val.point) (k y.val).2.2 (obs y.val.val.point))
  let κ:=Real.log a/T
  let A:=fun y:C=>(Bt T y).1/(a-1)
  let V:=fun u:ℝ×C=>(H.originalCenteredAffinePhase (L₀ u.2) (Real.exp (κ*u.1-w u.2)-A u.2)).1
  let J:=fun (r:ℝ)(u:ℝ×C)=>Q.actualExpBase (V u,r • N u)
  let t₀:=fun y:C=>(Real.log (A y)+w y)/κ
  let I:=𝓘(ℝ,Ω);let Z:=RModel.prod I
  let χ:=fun (s:ℝ)(y:C)=>(⟨P (orientedStationaryTime up s) y.val,inv _ _ y.property⟩:C)
  have per(y:C):χ T y=y:=(geom.1.2.2.1 y).1
  have zero(w:ℝ×C):J 0 w=V w:=by
    change Q.actualExpBase (V w,(0:ℝ) • N w)=V w
    rw [zero_smul]
    have zeroLaunch : (Q.actualExpPhase (V w,0)).1 = (V w,(0:E₀)).1 := congrArg (fun z:M×E₀=>z.1) (Q.actualExpPhase_zero_launch (V w))
    exact zeroLaunch
  have out:Q.outside=H.outside:=by cases up;exact H.horizonTimeReverse_outside;rfl
  have moves':∀s w,H.stationaryPhase (orientedStationaryTime up s) (V w,N w)=(V (w.1+s,χ s w.2),N (w.1+s,χ s w.2)):=geom.2.2.2.2.2.2.2.2
  have period(r t:ℝ)(y:C)(ex:J r (t,y)∈H.outside):J r (t+T,y)=H.flow.eval (orientedStationaryTime up T) (J r (t,y)):=by
    have v:=(the_same_real_positive_exterior_arm_flight_is_never_a_default_exponential_and_commutes_with_every_original_stationary_time H up χ V N pv moves' r (t,y) ex).2 T
    change J r (t+T,χ T y)=H.flow.eval (orientedStationaryTime up T) (J r (t,y)) at v
    rw [per y] at v
    exact v
  have step(y:C)(r t:ℝ)(ex:J r (t,y)∈H.outside):J r (t+T,y)∈H.outside:=(period r t y ex).symm ▸ H.outside_stationary _ ex
  obtain ⟨pack,compactMark,v,_,_,vsm,vpos,_,_,Ddef,writes,_⟩:=show ActualNamedOriginalArmFlightAtlas (H:=H) U C b B h up J κ T K D write from views
  have signed(t:ℝ)(y:C):=
    a_registered_original_gaussian_exponential_with_its_one_positive_entering_ray_has_the_exact_signed_exterior_and_an_open_physical_inverse_in_the_old_time_angular_product H Q out V J κ t y (cost t y) zero pv
      (the_native_positive_quadrant_of_a_periodic_material_arm_reaches_the_old_physical_DOC_on_a_true_radial_half_ray_at_every_finite_gaussian_time H J κ T y (pack y) kp tp (step y) t)
  obtain ⟨_,_,vs,gram,normal,_,ts,hit,_⟩:=geom
  refine ⟨ch,man,V,J,t₀,pack,v,vsm,vpos,fun i=>(congrFun Ddef i).symm,fun i z=>(congrFun (congrFun writes i) z).symm,vs,ts,cost,zero,period,fun t y=>(signed t y).1,?_⟩
  intro y
  let p:=y.val.val.point;let z:ℝ×C:=(t₀ y,y)
  let L:E₀:=mfderiv Z STModel V z (1,0)
  have base:V z=p:=hit y
  have pair: H.g (V z) L (N z)=1:=by
    have hg:Q.g=H.g:=by cases up <;> rfl
    rw [←hg];exact (normal z).1
  have nz:L≠0:=by
    intro bad
    rw [bad] at pair
    let G:ChartBilinear:=H.g (V z)
    let n₀:E₀:=N z
    have h0 : (G 0) n₀=0 := congrArg (fun F:E₀→L[ℝ]ℝ=>F n₀) (map_zero G)
    exact zero_ne_one (h0.symm.trans pair)
  have atV:H.g (V z) L L=0:=by
    have hg:Q.g=H.g:=by cases up <;> rfl
    have g0:=gram z ((1:ℝ),(0:Ω)) ((1:ℝ),(0:Ω))
    change Q.g (V z) L L = H.actualOrdinarySectionForm (fun q:C=>q.val.val.point) y 0 0 at g0
    rw [←hg]
    apply g0.trans
    unfold ClassificationInput.actualOrdinarySectionForm
    simp only [map_zero,ContinuousLinearMap.zero_apply]
  have null:H.g p L L=0:=((congrArg (fun q:M=>H.g q L L) base).symm).trans atV
  obtain ⟨_,_,_,faces⟩:=R.mixed
  obtain ⟨_,_,face,side,Nb,_,_,germ,no,center,_,graph,_⟩:=faces y.val
  have ord:p∈H.Hplus∨p∈H.Hminus:=by
    have o:=ordinary y.val y.property
    cases e:up
    · exact Or.inr (by simpa [e,p] using o)
    · exact Or.inl (by simpa [e,p] using o)
  have full:=H.actualS1_each_true_ordinary_label_is_full_exterior_germ ord y.val.val rfl
  have same:=two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point y.val.val H.outside side full germ
  have read:∀ᶠ w:M in 𝓝 p,∀q:H.outside,q.val=w→(q∈R.sectionSet↔face.rho w=0):=by
    filter_upwards [same.1,no.mem_nhds center] with q eq qN
    intro z hz
    subst q
    exact graph z ⟨qN,eq.mp z.property⟩
  have non:mfderiv STModel RModel face.rho p L≠0:=fun zero=>(not_lt_of_ge null.le) (face.tangent_positive L nz zero)
  have near':∀ᶠ w:M in 𝓝 (V (t₀ y,y)),∀q:H.outside,q.val=w→(q∈R.sectionSet↔face.rho w=0):=by rw [show V (t₀ y,y)=p from base];exact read
  have derivative:mfderiv STModel RModel face.rho (V (t₀ y,y)) L≠0:=by rw [show V (t₀ y,y)=p from base];exact non
  refine ⟨base,?_⟩
  exact every_true_finite_mark_on_the_original_periodic_ordinary_axis_exhausts_its_entire_nearby_section_in_the_invariant_product_of_the_two_fixed_normal_legs_and_the_original_angular_screen H R.sectionSet V J κ T (orientedStationaryTime up T) (t₀ y) y (pack y) kp tp (cost _ _) zero vs face.rho (by rw [show V (t₀ y,y)=p from base];exact face.rho_smooth) (by rw [show V (t₀ y,y)=p from base];exact face.rho_zero) near' derivative (signed _ y).1 period
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_actual_registered_ordinary_patch_of_the_partly_missing_original_component_exhausts_the_same_sections_finite_edge_by_its_own_positive_normal_product_and_registered_angular_label_with_the_literal_integer_stationary_flight
