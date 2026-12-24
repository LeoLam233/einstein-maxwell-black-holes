import C30RSeatEndsTheActualNondegenerateCapOnEitherSignedPagePullsBackToItsPreciseWholeRindlerFourMatrixAfterTheSameGenuineNormalizedAngularZoom
import C30RSeatEndsTheTrueMixedAxisAngularZoomHasExactlyItsOriginalSignedFourDifferentialColumnsIncludingTheBackwardsStationaryDriftOnEitherInstalledSwitchR2
import C30RSeatEndsTheGenuineMovingAngularFootOfATwoRatioRindlerBlowupHasItsActualCanonicalStaticMatrixAndStrictTimeInverseUsingOnlyTheThreeOriginalTracesAndPositiveScreenR2
import C30RSeatEndsTheRealAngularColumnsOfEitherSignedExtremeCapTransportItsActualIntrinsicScreenAndItsOriginalRotatingVectorThroughTheTrueStationaryTimeMapR3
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

private theorem actualPulledCapSlot
  (h:E→E)(G:E→Matrix Ix4 Ix4 ℝ)(z:E)(dh:DifferentiableAt ℝ h z)(i j:Ix4):
  actualCoordinatePull h G z i j=actualFillingPair4 (G (h z)) (fderiv ℝ h z (eAxis j)) (fderiv ℝ h z (eAxis i)):=by
  simp only [actualCoordinatePull,Matrix.mul_apply,Matrix.transpose_apply,actualFillingPair4,Finset.sum_mul,actual_axis_jacobian h z dh]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring


/-- Keep the actual signed cap and its true receiving material chart, including
its measured angular drift. Its normalized scalar product in the same
four columns as the physical raw field is the full diagonal Rindler model. -/
theorem the_installed_mixed_cap_of_the_canonical_family_on_the_actual_signed_double_reads_its_full_original_static_four_field_through_its_own_smooth_positive_time_row
 (F:C30RTod5OriginalAngularCapSeed R S)(j:T)(s:ℝ)(sS:s∈S)(kind:F.kind (R.label j)=.nondegenerate)
 (side gap ε κ T₀:ℝ)(branch:side^2=1)(gp:0<gap)(ep:0<ε)(center:Ω)
 (unitG:F.gapUnits (R.label j)=gap)(unitT:F.timeUnits (R.label j)=1)(gravity:F.κ (R.label j)=κ)
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
 (a θ:OpenPartialHomeomorph C Ω)(af:ContMDiffOn PC PC ∞ a a.source)(ab:ContMDiffOn PC PC ∞ a.symm a.target)
 (θf:ContMDiffOn PC PC ∞ θ θ.source)(θb:ContMDiffOn PC PC ∞ θ.symm θ.target)
 (G:∀x:C,TangentSpace PC x→TangentSpace PC x→ℝ)(Γ:C→ℝ)
 (isom:∀t x u v,G (P.eval t x) (mfderiv PC PC (P.eval t) x u) (mfderiv PC PC (P.eval t) x v)=G x u v)
 (z:E):
 let R₀:=c30rTod5CanonicalTravelSlots
 let w:=R₀ z;let q:= -w.1;let foot:=center+ε • w.2.2
 let x:=a.symm foot;let y:=P.eval q x
 let h:=actualMixedCorotatingSignedRatioInverse L side gap ε T₀ center P a θ
 let Z:=(actualAxisRepack (h z)).2;let η:=(L.symm Z).2
 let cap:=fun v:E=>F.producesIntrinsicCaps.writtenModel j s (actualAxisRepack v).2
 foot∈a.target→y∈θ.source→Z∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target→
 c30rTod5PhysicalSignedEndRadius (F.scale (R.label j)) ((L.symm Z).1/gap)=ε*w.2.1→
 F.Γ j (s,η)=Γ x→
 (∀v u:Ω,F.γ j (s,η) v u=G y (mfderiv PC PC θ.symm (θ y) v) (mfderiv PC PC θ.symm (θ y) u))→
 F.Y j (s,η)=deriv (fun t:ℝ=>θ (P.eval t y)) 0→
 ∀(g:Ω→L[ℝ]Ω→L[ℝ]ℝ),(∀v u,g v u=G x (mfderiv PC PC a.symm foot v) (mfderiv PC PC a.symm foot u))→
 (∀v u,g v u=g u v)→∀i l:Ix4,
 (ε⁻¹^2)*actualCoordinatePull h cap z i l=
 actualUnequalRindlerStaticFourGram (Γ x) 1 1 κ w.2.1 g i l:=by
 intro R₀ w q foot x y h Z η cap az yt live radius normal scr Yt g gram sym i l
 let J:=fderiv ℝ (fun v:Ω=>θ (P.eval q (a.symm v))) foot
 let Y₀:=deriv (fun t:ℝ=>θ (P.eval t y)) 0
 have cur:=the_actual_chart_derivative_on_the_extreme_cap_transports_its_own_stationary_screen_and_spatial_rotation_at_every_old_time
     P flow a θ af ab θf θb q foot az yt G (fun _=>0) (isom q x) (by simp)
 have gv(u v:Ω):F.γ j (s,η) (J u) (J v)=g u v:=(scr _ _).trans ((cur.2.1 u v).trans (gram u v).symm)
 have cols:=the_true_original_mixed_two_axis_zoom_has_the_literal_compensated_time_and_spatial_columns_of_its_own_signed_physical_material_chart
     L side gap ε T₀ center P flow a θ ab θf z az yt
 have pull:=the_actual_nondegenerate_parameterized_cap_in_its_installed_signed_room_reads_the_full_Rindler_matrix_on_the_genuine_compensated_angular_blowup
      F j s Z kind sS live gap ε w.2.1 side κ ep gp branch unitG unitT gravity radius g Y₀ J gv Yt
      (fun v:V=>fderiv ℝ h z (R₀.symm v)) cols (R₀ (eAxis l)) (R₀ (eAxis i))
 rw [R₀.symm_apply_apply,R₀.symm_apply_apply] at pull
 have nz:side≠0:=by intro hn;rw [hn] at branch;norm_num at branch
 have hs:=the_mixed_physical_receiving_angle_and_its_same_actual_zero_cut_label_give_a_genuine_foliated_smooth_coordinate_change_on_either_page_of_every_positive_ratio_switch
     L side gap ε T₀ nz gp.ne' ep.ne' center P flow a θ af ab θf θb z az yt
 have dh:DifferentiableAt ℝ h z:=hs.1.differentiableAt (by simp)
 rw [actualPulledCapSlot h cap z dh]
 change (ε⁻¹^2)*actualFillingPair4 (F.producesIntrinsicCaps.writtenModel j s Z) _ _=_
 rw [pull,normal]
 change c30rTod5StationaryPhysicalCappedTube (Γ x*(κ*w.2.1)^2) (Γ x) g 0
    ((eAxis l) 0,(eAxis l) 1,(eAxis l) 2,(eAxis l) 3)
    ((eAxis i) 0,(eAxis i) 1,(eAxis i) 2,(eAxis i) 3)=_
 have zz:((0,0):Ω)=0:=rfl
 fin_cases i <;>fin_cases l <;>simp [c30rTod5StationaryPhysicalCappedTube,actualUnequalRindlerStaticFourGram,eAxis,zz] <;>
  first | exact sym _ _ | ring

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_installed_mixed_cap_of_the_canonical_family_on_the_actual_signed_double_reads_its_full_original_static_four_field_through_its_own_smooth_positive_time_row
