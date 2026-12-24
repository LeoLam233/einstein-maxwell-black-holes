import C30RSeatEndsTheOriginalOrdinaryArmsTrueSpacetimeReadingOnThePhysicalSignedDoubleKeepsTheCanonicalErnstTensorInItsUnequalNormalCoordinatesThroughoutTheActualReceivingGerm
import C30RSeatEndsTheOriginalOrdinaryGaussianSwitchHasBothTruePhysicalTimeOrientationsInItsGenuineSmoothSignedCoordinateChangeWithTheExactCompensatedAngularAndRadialColumnsR2
import C30RTod5TheActualOrdinaryPositiveGravityStationaryClockKeepsItsPreciseTwoNormalRatioAndItsOwnTrueBoostAtEveryRealTime
import C30RSeatEndsThePositiveRatioBlowupInTheSameActualSignedMixedSwitchReadsItsOriginalPhysicalFourEventWithTheMovingAngleAndEveryGlobalStationaryTranslateR2
import C30RTod5TheRealTwoAxisFlightReadsTheOldStationaryProductAsTheVerySameSignedRindlerTransitionOnAnOpenGerm
import C30RSeatEndsTheGenuineTwoUnequalRatioRindlerWriterHasBothOfItsExactNormalJacobianColumnsAndItsOriginalAngularColumnsThroughEveryActualRescaledTimeR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

theorem the_genuine_ordinary_signed_receiving_zoom_reads_the_installed_raw_Ernst_metric_in_the_original_two_normal_units_and_owns_the_physical_first_time_row_in_either_orientation
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)
 (p:I→OpenPartialHomeomorph ℝ ℝ)(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω){φ:I→ℝ→ℝ}
 (D:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (A:ActualFillingOriginalInteriorAndTerminalCharts (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) Ω)
 (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
 (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
 (native:letI:=H.actualOrbitChartedSpace;∀p q,q∈(A.core p).source→q.val∈(extChartAt CutModel p).source ∧ L (A.core p q)=(extChartAt CutModel p) q.val)
 (j:Σ i,J i)(p₀:Q)(page:Bool)(g:ℝ)(gp:0<g)(shape:∀s,(p j.1) s=g*(Real.exp (-s)-Real.exp (-(c j.1))))
 [ChartedSpace Ω (Y j.1)][IsManifold 𝓘(ℝ,Ω) ∞ (Y j.1)] (k:Y j.1)(J₀:ℝ→ℝ×Y j.1→M)(κ σ l η:ℝ)(kp:0<κ)(σg:σ^2=1)
 (P:StationaryFlow (Y j.1))(flow:ContMDiff (RModel.prod 𝓘(ℝ,Ω)) 𝓘(ℝ,Ω) ∞ (fun u:ℝ×Y j.1=>P.eval u.1 u.2))
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×Y j.1,∀t:ℝ,H.flow.eval t (J₀ r v)=J₀ r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,(e j.1).symm (s,y))).val=J₀ ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y))
 (T₀:ℝ)(B:ActualNativeGaussianFermiWriter H J₀ κ T₀ k)(center:Ω)(side T s:ℝ)(signed:|side|=1)(z:E):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let ε:=c30rTod5OriginalRatioScale false (c j.1)
 let μ:=Real.sqrt (κ/2)
 let r:=fun w:E=>ε*(axisRead 1 w)
 let t:=axisRead (0:Ix4)
 let a:=fun w:E=>center+ε • (axisRead 2 w,axisRead 3 w)
 let u:=fun w:E=>P.eval (-t w) ((chartAt Ω k).symm (a w))
 let signedZ:=fun w:E=>L (side*g*ε*((axisRead 1 w)-1/4),θ j.1 j.2 (u w))
 let q:=fun w:E=>((C.chart (.inr j)).symm (signedZ w)).val.2.val
 let x:=fun w:E=>c30rTod5LiftArmScreen center+ε • actualTwoRatioRindlerShape μ μ⁻¹ κ w
 let a₀:=chartAt Ω k
 let θ₀:=θ j.1 j.2
 let h:=actualOrdinaryOrientedRatioInverse L side g ε T σ center P a₀ θ₀
 let old:=fun v:E=>c30rTod5RawFromOneActualOriginalHome N Qe C (.inr j) page p₀ s (actualAxisRepack v).2
 (ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ θ₀ θ₀.source) → (ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ θ₀.symm θ₀.target) →
 (signedZ z∈C.trueTransitionDomain (.inr j) (.inl (page,p₀))) → (1/4<axisRead 1 z) → (0<r z) →
 ((κ/2)*(r z)^2<η) → (l< -Real.log (r z)) → (a z∈a₀.target) → (u z∈θ₀.source) →
 (signedZ z∈(C.chart (.inr j)).target) → (x z∈B.O) →
 ContDiffAt ℝ ∞ h z ∧ IsUnit (actualChartJacobian h z).det ∧ actualChartJacobian h z 0 0=σ ∧
 (∀i:Ix3,actualChartJacobian h z 0 i.succ=0) ∧
 (fun w=>(ε⁻¹^2) • actualCoordinatePull h old w)=ᶠ[𝓝 z]actualRindlerShrunkFourTensor (actualArmSpacetimeRead J₀ κ k) Qe s ε (c30rTod5LiftArmScreen center) (actualTwoRatioRindlerShape μ μ⁻¹ κ):=by
 intro C ε μ r t a u signedZ q x a₀ θ₀ h old yf yr tt band rr sm deep az uy tz xx
 have ep:0<ε:=by change 0<4*Real.exp (-(c j.1));positivity
 have mp:0<μ:=Real.sqrt_pos.2 (half_pos kp)
 have ss:side≠0:=by intro eq;rw [eq,abs_zero] at signed;norm_num at signed
 have real:=the_same_ordinary_gaussian_positive_switch_reads_its_own_old_orbit_and_actual_spacetime_event_in_the_two_unequal_normal_units_on_a_full_neighborhood_for_any_common_time_translate N e c p θ D L A dom read j g gp shape k J₀ κ σ l η kp σg P flow.continuous flight event center side T signed z band rr sm deep az uy tz
 have actualRead(w:E):actualAxisRepack (h w)=(T+σ*(t w),signedZ w):=by
    change actualAxisRepack (actualAxisRepack.symm _)=_;rw [actualAxisRepack.apply_symm_apply];rfl
 have der:=the_actual_unequal_normal_ordinary_chart_has_a_genuine_foliated_coordinate_inverse_with_its_original_time_orientation_on_both_pages_of_the_physical_double L side g ε T σ σg ss gp.ne' ep.ne' center P flow a₀ θ₀ (contMDiffOn_chart (I:=𝓘(ℝ,Ω)) (x:=k)) (contMDiffOn_chart_symm (I:=𝓘(ℝ,Ω)) (x:=k)) yf yr z az uy
 refine ⟨der.1,der.2.1,der.2.2.1,der.2.2.2,?_⟩
 have zn:(actualAxisRepack (h z)).2∈C.trueTransitionDomain (.inr j) (.inl (page,p₀)):=by rw [actualRead];exact tt
 have zoom:x z 0=(r z*μ)*Real.exp (κ*t z) ∧ x z 1=(r z*μ⁻¹)*Real.exp (-(κ*t z)):=by
   dsimp only [x,r,t];constructor <;>simp [actualTwoRatioRindlerShape,c30rTod5LiftArmScreen,eAxis,axisRead] <;>ring
 apply the_raw_side_of_the_physically_installed_ordinary_gaussian_switch_under_the_actual_four_dimensional_receiving_zoom_is_the_same_canonical_Ernst_tensor_on_every_stationary_translate N Qe A L native j p₀ page s T ε μ μ⁻¹ κ T₀ J₀ k B center h z zn der.1 xx (zoom.1.symm ▸ mul_pos (mul_pos rr mp) (Real.exp_pos _)) (zoom.2.symm ▸ mul_pos (mul_pos rr (inv_pos.mpr mp)) (Real.exp_pos _))
 filter_upwards [real] with w hw
 change H.flow.eval T (actualArmSpacetimeRead J₀ κ k (x w))=(N.product ((actualAxisRepack (h w)).1,((C.chart (.inr j)).symm (actualAxisRepack (h w)).2).val.2.val)).val
 rw [actualRead];exact hw.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_ordinary_signed_receiving_zoom_reads_the_installed_raw_Ernst_metric_in_the_original_two_normal_units_and_owns_the_physical_first_time_row_in_either_orientation
