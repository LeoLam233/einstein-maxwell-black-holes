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

/-- The case of a missing zero is precisely the case where one must NOT ask
for a bifurcation foot.  At the old positive axis event, use the signed ordinary
Gaussian immersion which already defines this same arm's normal readers.
The normalized transverse N has pairing one with the clock column.  That column
is null by the physical screen equation, and so cannot annihilate the original
section's spacelike defining covector. -/
theorem the_positive_original_arm_of_a_partially_missing_component_exhausts_the_entire_section_germ_at_each_actual_finite_mark_by_the_unique_smooth_root_in_the_very_same_signed_gaussian_inverse
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (k:edgeOf R.sectionSet→Bool×(M×E₀))(U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→P s y∈C)(T a:ℝ)
    (tp:0<T)(kp:0<Real.log a/T)
    (ordinary:∀y∈C,y.val.point∈(if up then H.Hplus else H.Hminus))
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K:Set ↥C)(D:↥C→Set ↥C)(write:↥C→Ω×↥C→M)
    (reg:ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b up C inv T a B h K D write):
    ∃ch:ChartedSpace Ω C,letI:=ch
    ∃man:IsManifold 𝓘(ℝ,Ω) ∞ C,letI:=man
    ∃(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(t₀:C→ℝ),
      let I:=𝓘(ℝ,Ω);let Z:=RModel.prod I;let κ:=Real.log a/T
      ActualNamedOriginalArmFlightAtlas (H:=H) U C b B h up J κ T K D write ∧
      ContMDiff Z STModel ∞ V ∧ ContMDiff I RModel ∞ t₀ ∧
      (∀t y,ActualRegularLogGaussianPrice H V J κ t y) ∧ (∀w,J 0 w=V w) ∧
      (∀t y,∀ᶠ z:ℝ×(ℝ×C) in 𝓝 ((0:ℝ),(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1) ∧ ∀y:C,
        let p:=y.val.val.point;let z:ℝ×C:=(t₀ y,y);let L:=mfderiv Z STModel V z (1,0)
        V z=p ∧ ∃ρ:M→ℝ,ContMDiffAt STModel RModel ∞ ρ p ∧ ρ p=0 ∧
          (∀ᶠ w:M in 𝓝 p,∀q:H.outside,q.val=w→(q∈R.sectionSet↔ρ w=0)) ∧
          L≠0 ∧ H.g p L L=0 ∧ mfderiv STModel RModel ρ p L≠0 ∧
          let e:=chartAt Ω y;let x:ℝ×Ω:=(0,e y)
          ∃g:ℝ×Ω→ℝ,g x=t₀ y ∧ ContDiffAt ℝ ∞ g x ∧
           let root:=fun w:ℝ×C=>g (w.1,e w.2)
           (∀ᶠ w:ℝ×C in 𝓝 (0,y),0<w.1→∃q:H.outside,q.val=J w.1 (root w,w.2) ∧ q∈R.sectionSet) ∧
           ∀V'∈𝓝 y,∀δ>0,∀ᶠ m:M in 𝓝 p,∀q:H.outside,q.val=m→q∈R.sectionSet→∃r∈Ioo (0:ℝ) δ,∃i∈V',J r (root (r,i),i)=m:=by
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
  have step(y:C)(r t:ℝ)(ex:J r (t,y)∈H.outside):J r (t+T,y)∈H.outside:=by
    have v:=(the_same_real_positive_exterior_arm_flight_is_never_a_default_exponential_and_commutes_with_every_original_stationary_time H up χ V N pv moves' r (t,y) ex).2 T
    change J r (t+T,χ T y)=H.flow.eval (orientedStationaryTime up T) (J r (t,y)) at v
    rw [per y] at v
    exact v.symm ▸ H.outside_stationary _ ex
  obtain ⟨pack,_⟩:=show ActualNamedOriginalArmFlightAtlas (H:=H) U C b B h up J κ T K D write from views
  have signed(t:ℝ)(y:C):=
    a_registered_original_gaussian_exponential_with_its_one_positive_entering_ray_has_the_exact_signed_exterior_and_an_open_physical_inverse_in_the_old_time_angular_product H Q out V J κ t y (cost t y) zero pv
      (the_native_positive_quadrant_of_a_periodic_material_arm_reaches_the_old_physical_DOC_on_a_true_radial_half_ray_at_every_finite_gaussian_time H J κ T y (pack y) kp tp (step y) t)
  obtain ⟨_,_,vs,gram,normal,_,ts,hit,_⟩:=geom
  refine ⟨ch,man,V,J,t₀,views,vs,ts,cost,zero,fun t y=>(signed t y).1,?_⟩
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
  obtain ⟨g,g0,gs,gr⟩:=the_true_signed_gaussian_inverse_and_transverse_cut_covector_at_a_finite_material_axis_mark_give_the_same_original_sections_unique_smooth_height_over_actual_radius_and_angle H R.sectionSet V J κ (t₀ y) y (cost _ _) zero vs face.rho (by rw [show V (t₀ y,y)=p from base];exact face.rho_smooth) (by rw [show V (t₀ y,y)=p from base];exact face.rho_zero) near' derivative
  have exhaust:=the_entire_exterior_germ_of_the_old_cut_at_one_finite_gaussian_mark_is_covered_by_the_unique_native_clock_root_on_each_arbitrarily_thin_positive_radial_and_angular_window H.outside R.sectionSet J y (t₀ y) p ((zero _).trans base) (signed _ y).2 (signed _ y).1 g g0 gs.continuousAt gr
  exact ⟨base,face.rho,face.rho_smooth,face.rho_zero,read,nz,null,non,g,g0,gs,exhaust⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_original_arm_of_a_partially_missing_component_exhausts_the_entire_section_germ_at_each_actual_finite_mark_by_the_unique_smooth_root_in_the_very_same_signed_gaussian_inverse
