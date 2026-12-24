import C30RSeatEndsTheActualMixedCanonicalCapOnEitherSheetPullsBackThroughItsOwnGenuineAngularZoomToTheWholeStaticFourMetricWithoutPrescribingTheCompensatedColumnsR2
import C30RSeatEndsTheIntrinsicErnstScreenAndTheActualCanonicalCapSeedReadTheSamePositiveParameterAtEveryPointOfItsTrueRotatedReceivingAngleChart
import C30RSeatEndsTheGenuineStationaryAngularMotionOfTheOriginalExtremeMaterialCapPreservesEveryCanonicalRankOneScreenAndCarriesItsPhysicalCorotatingDriftAtEveryTime
import C30RSeatEndsTheTrueMovingTwoAxisComparisonCapEqualsItsActualSignedNormalAndAngularBlocksOnTheFullOpenReceivingRatioGerm
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ContinuousLinearMap Matrix Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M U C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
variable {H:ClassificationInput (M:=M) (S:=U)}{K:Set (C30RBase H)}{d:K→ℝ}{T I:Type*}[Fintype I]
variable {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ω}
variable {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S:Set ℝ}


local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
theorem the_same_registered_mixed_angular_seed_and_its_original_metric_isometry_pay_the_actual_installed_canonical_cap_at_every_positive_parameter_and_original_ratio_with_no_independent_transformed_field
 (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R S)
 (j:T)(s:ℝ)(sS:s∈S)(kind:F.kind (R.label j)=.nondegenerate)
 (side gap ε κ T₀:ℝ)(branch:side^2=1)(gp:0<gap)(ep:0<ε)(center:Ω)
 (unitG:F.gapUnits (R.label j)=gap)(unitT:F.timeUnits (R.label j)=1)(gravity:F.κ (R.label j)=κ)
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
 (a θ:OpenPartialHomeomorph C Ω)(af:ContMDiffOn PC PC ∞ a a.source)(ab:ContMDiffOn PC PC ∞ a.symm a.target)
 (θf:ContMDiffOn PC PC ∞ θ θ.source)(θb:ContMDiffOn PC PC ∞ θ.symm θ.target)
 (γ:∀x:C,TangentSpace PC x→TangentSpace PC x→ℝ)(tr:C→ℝ×ℝ×ℝ)
 (isom:∀t x u w,γ (P.eval t x) (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x w)=γ x u w)
 (ti:∀t x,tr (P.eval t x)=tr x)
 (original:∀y∈θ.source,O.Γ j (1,θ y)=1 ∧
    (∀v w:Ω,O.γ j (1,θ y) v w=γ y (mfderiv PC PC θ.symm (θ y) v) (mfderiv PC PC θ.symm (θ y) w)) ∧
    O.Y j (1,θ y)=deriv (fun t:ℝ=>θ (P.eval t y)) 0)
 (par:∀η:Ω,let g:=O.γ j (1,η);let v:=O.Y j (1,η);let u:=tr (θ.symm η)
    let h:=actualAngularCapCanonicalFactor s (g v v) u.1 u.2.1 u.2.2
    F.Γ j (s,η)=h*O.Γ j (1,η) ∧ F.γ j (s,η)=h • c30rTod5NativeSharpEndScreen g v (actualAngularCapJitter s) ∧ F.Y j (s,η)=O.Y j (1,η))
 (g:Ω→Bil)(V₀:Ω→Ω)(z:E):
 let slots:=c30rTod5CanonicalTravelSlots
 let w:=slots z;let foot:=center+ε • w.2.2
 let x:=a.symm foot;let y:=P.eval (-w.1) x
 let h:=actualMixedCorotatingSignedRatioInverse L side gap ε T₀ center P a θ
 let Z:=(actualAxisRepack (h z)).2
 let cap:=fun v:E=>F.producesIntrinsicCaps.writtenModel j s (actualAxisRepack v).2
 let H₀:=fun (p:ℝ)(m:Ω)=>let u:=tr (a.symm m);actualAngularCapCanonicalFactor p (g m (V₀ m) (V₀ m)) u.1 u.2.1 u.2.2
 let H₂:=fun (p:ℝ)(m:Ω)=>c30rTod5NativeSharpEndScreen (g m) (V₀ m) (actualAngularCapJitter p)
 let C₀:=fun (p:ℝ)(m:Ω)(k l:Ix4)=>H₀ p m*((eAxis k 0*eAxis l 1+eAxis k 1*eAxis l 0)/2+H₂ p m (eAxis k 2,eAxis k 3) (eAxis l 2,eAxis l 3))
 foot∈a.target→y∈θ.source→Z∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target→
 c30rTod5PhysicalSignedEndRadius (F.scale (R.label j)) ((L.symm Z).1/gap)=ε*w.2.1→
 (∀u v:Ω,g foot u v=γ x (mfderiv PC PC a.symm foot u) (mfderiv PC PC a.symm foot v))→
 (∀u v:Ω,g foot u v=g foot v u)→
 V₀ foot=deriv (fun t:ℝ=>a (P.eval t x)) 0→
 (ε⁻¹^2) • actualCoordinatePull h cap z=actualMeasuredRindlerCapInItsMovingAngularRatio C₀ (actualTwoRatioRindlerShape 1 1 κ) center ε s z:=by
 intro slots w foot x y h Z cap H₀ H₂ C₀ live ys tz rad gram sy vel
 let Y:=fun u:C=>mfderiv RModel PC (fun t:ℝ=>P.eval (1*t) u) 0 (1:ℝ)
 let q:=fun u:C=>γ u (Y u) (Y u)
 let hs:=fun (p:ℝ)(u:C)=>actualAngularCapCanonicalFactor p (q u) (tr u).1 (tr u).2.1 (tr u).2.2
 let gg:=fun (p:ℝ)(u:C)(v w:TangentSpace PC u)=>let l:=actualAngularCapJitter p
      hs p u*(γ u v w-l*(2+l*q u)/(1+l*q u)^2*γ u (Y u) v*γ u (Y u) w)
 have old:=the_stationary_motion_of_the_original_charged_angular_room_has_its_true_corotating_vector_and_its_entire_canonical_parameter_family_of_screen_isometries P flow (fun w:ℝ×C=>w.2) contMDiff_snd (fun _=>rfl) (fun _ _ _=>rfl) 1 γ (fun _=>1) tr isom (fun _ _=>rfl) ti
 have keep:∀t u v m,gg s (P.eval t u) (mfderiv PC PC (P.eval t) u v) (mfderiv PC PC (P.eval t) u m)=gg s u v m:=fun t u=>(old.2.2 s t u).2
 have stay:hs s y=hs s x:=by simpa only [mul_one] using (old.2.2 s (-w.1) x).1
 let η:=(L.symm Z).2
 have angle:η=θ y:=by
    dsimp only [η,Z,h,actualMixedCorotatingSignedRatioInverse]
    simp only [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply] <;> rfl
 obtain ⟨originalNormal,og,oy⟩:=original y ys
 have paid:=the_true_rotated_angle_readings_of_the_fixed_native_cap_seed_and_its_own_three_potential_Ernst_deformation_are_the_intrinsic_screen_on_every_original_receiving_tangent P flow θ θf θb 1 s y ys γ (fun _=>1) tr (O.γ j (1,θ y)) (O.Y j (1,θ y)) (O.Γ j (1,θ y)) og (by simpa only [one_smul] using oy) originalNormal
 have atθ:=par (θ y);simp only [θ.left_inv ys] at atθ
 have n:F.Γ j (s,η)=hs s x:=by rw [angle,atθ.1];exact paid.1.trans (by simpa only [mul_one] using stay)
 have gθ:∀u v:Ω,F.γ j (s,η) u v=gg s y (mfderiv PC PC θ.symm (θ y) u) (mfderiv PC PC θ.symm (θ y) v):=by
    intro u v;rw [angle,atθ.2.1];exact paid.2 u v
 have vy:F.Y j (s,η)=deriv (fun t:ℝ=>θ (P.eval t y)) 0:=by rw [angle,atθ.2.2,oy]
 have xa:x∈a.source:=a.map_target live
 have xread:a x=foot:=a.right_inv live
 have inG:∀u v:Ω,g foot u v=γ x (mfderiv PC PC a.symm (a x) u) (mfderiv PC PC a.symm (a x) v):=by rw [xread];exact gram
 have pay:=the_true_rotated_angle_readings_of_the_fixed_native_cap_seed_and_its_own_three_potential_Ernst_deformation_are_the_intrinsic_screen_on_every_original_receiving_tangent P flow a af ab 1 s x xa γ (fun _=>1) tr (g foot) (V₀ foot) 1 inG (by simpa only [one_smul] using vel) rfl
 let k:=H₀ s foot • H₂ s foot
 have price:H₀ s foot=hs s x:=by simpa only [mul_one] using pay.1
 have marked:∀u v:Ω,k u v=gg s x (mfderiv PC PC a.symm foot u) (mfderiv PC PC a.symm foot v):=by
    intro u v; have eq:=pay.2 u v;rw [xread] at eq;exact eq
 have ksy:∀u v:Ω,k u v=k v u:=by
    intro u v
    change H₀ s foot*(g foot u v-_*((g foot (V₀ foot) u)*(g foot (V₀ foot) v)))=
      H₀ s foot*(g foot v u-_*((g foot (V₀ foot) v)*(g foot (V₀ foot) u)))
    rw [sy u v,mul_comm (g foot (V₀ foot) u) (g foot (V₀ foot) v)]
 have eq:=the_installed_mixed_cap_of_the_canonical_family_on_the_actual_signed_double_reads_its_full_original_static_four_field_through_its_own_smooth_positive_time_row F j s sS kind side gap ε κ T₀ branch gp ep center unitG unitT gravity P flow a θ af ab θf θb (gg s) (hs s) keep z live ys tz rad n gθ vy k marked ksy
 have cap₀:=the_true_all_time_rindler_comparison_pays_its_lapse_and_radial_and_screen_blocks_at_the_actual_moving_mark_without_setting_either_normal_ratio_equal_to_one 1 1 κ H₀ H₂ s ε center z
 ext i l
 rw [show ((ε⁻¹^2) • actualCoordinatePull h cap z) i l=_ from eq i l]
 change actualUnequalRindlerStaticFourGram (hs s x) 1 1 κ w.2.1 k i l=_
 rw [←price,show actualMeasuredRindlerCapInItsMovingAngularRatio C₀ (actualTwoRatioRindlerShape 1 1 κ) center ε s z i l=_ from cap₀ i l]
 change actualUnequalRindlerStaticFourGram (H₀ s foot) 1 1 κ w.2.1 k i l=H₀ s foot*(1*1*(eAxis i 1*eAxis l 1-κ^2*w.2.1^2*eAxis i 0*eAxis l 0)+H₂ s foot (eAxis i 2,eAxis i 3) (eAxis l 2,eAxis l 3))
 have zz:((0,0):Ω)=0:=rfl
 fin_cases i <;>fin_cases l <;>simp [k,actualUnequalRindlerStaticFourGram,eAxis,zz,_root_.smul_apply,smul_eq_mul] <;>ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_registered_mixed_angular_seed_and_its_original_metric_isometry_pay_the_actual_installed_canonical_cap_at_every_positive_parameter_and_original_ratio_with_no_independent_transformed_field
