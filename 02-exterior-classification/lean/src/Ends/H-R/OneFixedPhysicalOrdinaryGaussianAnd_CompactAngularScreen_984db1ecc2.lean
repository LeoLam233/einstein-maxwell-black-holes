import C30RSeatEndsOneFiniteCoverOnTheSameCompactPositiveAngularBodyGivesBothOriginalAndInstalledPowerMarginsAndTheirJointTrueJacobianWindowsR3
import C30RSeatEndsEveryPointPhysicallyRetainedOnEachOfTheThreePositiveEndTypesHasItsOwnTrueOpenUncutMetricPowerAndInvertibleOldChartAtEveryStationaryTimeR2
import C30RSeatEndsEveryPointOnEitherClosedEdgeAndEveryParametricInteriorPointOfTheOrdinaryInstalledPhysicalSwitchAutomaticallyUsesOneOfTheOriginalFiniteReceivingRoomsWithUniformPowerAndJetPricesR2WithTheActualOpenRadius
import C30RSeatEndsOneAlreadyFixedAngularPowerCoverShrinksToAnyActualPhysicalRadialFlightOrTimeDomainWithoutChangingItsMetricCurvatureOrChosenCapAndReceivingBodies
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Matrix Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
universe uI
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}{I:Type uI}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
set_option backward.isDefEq.respectTransparency false
open Tod3.StationaryTransform
set_option maxHeartbeats 0 in
theorem the_actual_ordinary_positive_normal_flight_and_its_fixed_Fermi_columns_already_have_a_common_finite_material_cover_from_their_local_retained_installed_and_first_jet_prices (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,Y i→OpenPartialHomeomorph (Y i) Ω)(i:I)
 [ChartedSpace Ω (Y i)][CompactSpace (Y i)] (J₀:ℝ→ℝ×Y i→M)(κ σ l η:ℝ)(P:StationaryFlow (Y i))
 (T₀:ℝ)(B:∀m:Y i,ActualNativeGaussianFermiWriter H J₀ κ T₀ m)
 (γ:∀y:Y i,TangentSpace PC y→TangentSpace PC y→ℝ)(tr:Y i→ℝ×ℝ×ℝ)
 (sc:Y i→Ω→Bil)(velocity:Y i→Ω→Ω) (b pwr:ℝ)

 (kp:0<κ)(ep:0<η)(Z:Set E)(angleCover:∀k:Y i,k∈(θ i k).source):
 let angles:=fun k:Y i=>chartAt Ω k
 let domains:Y i→Set E:=fun k:Y i=>(B k).O
 let P₀:=fun (k:Y i)(U:Set Ω)=>ActualInstalledOrdinaryPhysicalPowerPriceOnBothClosedSwitches.{_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ k J₀ κ σ l η P T₀ B γ tr (sc k) (velocity k) U b pwr Z
 let J₁:=fun (k:Y i)(U:Set Ω)=>ActualInstalledOrdinaryPhysicalFirstJetPriceOnBothClosedSwitches.{_,_,_,_,_,uI} N Qe e θ ⟨i,k⟩ k J₀ κ σ l η P T₀ B γ tr (sc k) (velocity k) U Z
 let raw:=fun (k:Y i)(s ε:ℝ)(v:Ω)=>actualRindlerShrunkFourTensor (actualArmSpacetimeRead J₀ κ k) Qe s ε (c30rTod5LiftArmScreen v) (actualTwoRatioRindlerShape (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ)
 (∀k:Y i, ∃U:Set Ω,IsOpen U ∧ angles k k∈U ∧
   ∀K:Set Ω,IsCompact K→K⊆U→(∃d>0,∃m>0,OriginalUntouchedPhysicalRetainedPositivePowerAt (raw k) K b pwr Z d m) ∧ P₀ k K ∧ J₁ k K)→
 ∃room:(Y i)→Set Ω,(∀k,IsOpen (room k) ∧ angles k k∈room k) ∧
 OneTrueFinitePowerCoverWithBothOldAndInstalledCurvaturesAndTheActualFirstJet angles (fun k=>(θ i k).source) room domains (Real.sqrt (κ/2)) (Real.sqrt (κ/2))⁻¹ κ η l (fun k U=>OriginalUntouchedPhysicalRetainedPositivePowerAt (raw k) U b pwr Z) (fun k U d m=>∃h:P₀ k U,originalInstalledPhysicalPowerAt h d m) (fun k U d M=>∃h:J₁ k U,originalInstalledPhysicalFirstJetAt h d M):=by
 classical
 intro angles domains P₀ J₁ raw pay
 choose room opened center old using pay
 refine ⟨room,fun k=>⟨opened k,center k⟩,?_⟩
 have foot (k:Y i):c30rTod5LiftArmScreen (angles k k)∈domains k:=by
   have atK:c30rTod5LiftArmScreen (angles k k)=nativeArmOriginalCenter k:=by
     ext n
     fin_cases n <;> simp [angles,c30rTod5LiftArmScreen,nativeArmOriginalCenter,eAxis]
   rw [atK];exact (B k).center
 refine the_same_compact_set_of_original_angles_pays_a_single_finite_system_of_real_normal_rooms_at_one_cutoff_for_both_installed_and_retained_power_graph_signs_and_the_identical_first_jet
   angles (mem_chart_source Ω) (fun k=>(θ i k).source) (fun k=>(θ i k).open_source) angleCover room opened center
   domains (fun k=>(B k).O.isOpen) foot _ _ κ η l ep kp _ _ _ ?_
 intro k K kc kr
 obtain ⟨r,hA,hJ⟩:=old k K kc kr
 have a:=hA
 have j:=hJ
 obtain ⟨da,ap,m,mp,act⟩:=a
 obtain ⟨dj,jp,v,vp,jet⟩:=j
 exact ⟨r,⟨da,ap,m,mp,hA,act⟩,⟨dj,jp,v,vp,hJ,jet⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_ordinary_positive_normal_flight_and_its_fixed_Fermi_columns_already_have_a_common_finite_material_cover_from_their_local_retained_installed_and_first_jet_prices
