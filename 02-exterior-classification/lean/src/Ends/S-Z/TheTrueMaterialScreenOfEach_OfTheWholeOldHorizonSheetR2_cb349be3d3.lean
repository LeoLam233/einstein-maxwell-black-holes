import C30RSeatEndsTheTrueDegenerateGaussianMetricAndItsOwnFaradayFieldHaveUniformLinearNearHorizonLimitsForAllTwelveNormalizedPhysicalComponentsAndEveryScaledWordAtAllMaterialTimesR4
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



/-- Erasing the generator time is justified on the actual whole sheet.
The angular quadratic form is the induced original g in exactly the same y
coordinates. Neither periodicity alone nor replacement of the metric suffices. -/
theorem the_original_normalized_Gaussian_screen_at_every_material_time_is_the_same_time_zero_metric_of_the_same_collar_label
 (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ T σ δ:ℝ)(O:Set (ℝ×ℝ))
 (field:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T σ δ O)
 (jets:ActualNormalizedElectrovacGaussianJetsOnTheSameNativeAngle H X κ δ O):
 let K:=actualSingleNullCollarRead;let Y:=X∘K;let g:=restMassActualNativeSpacetimeTensorPull Y H.g
 let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
 ∀z∈W,∀i j:Fin 2,
   g (gncActualRadialFoot z) (gncOriginalScreenAxis i) (gncOriginalScreenAxis j)=
   g (actualNHReferenceRadialScaleCL 0 z) (gncOriginalScreenAxis i) (gncOriginalScreenAxis j):=by
 intro K Y g W z hz i j
 obtain ⟨tube,norm,form,_edge,_physical⟩:=field
 obtain ⟨wo,seg,time,_,_,_,_,_,_,_⟩:=tube
 obtain ⟨_,js⟩:=jets
 let u:=gncActualRadialFoot z
 have uw:u∈W:=by
   have h:=seg z hz (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
   simpa only [gncActualRadialSegment,zero_smul,zero_mul,add_zero,u] using h
 have ur:axisRead 1 u=0:=(gnc_actual_radial_foot_same_sheet z).1
 have eu:gncActualGaussianEraseTime u=actualNHReferenceRadialScaleCL 0 z:=by
   ext i;fin_cases i <;> simp [u,gncActualGaussianEraseTime,gncActualRadialFoot,actualNHReferenceRadialScaleCL,axisRead,eAxis,smul_eq_mul]
 have got(f:SpaceTimeModel→ℝ)(h:∀n:ℕ,gncActualTimeFlatOrder W (n+1) f):
   f u=f (actualNHReferenceRadialScaleCL 0 z):=by
   have flat:∀n:ℕ,gncActualTimeFlatOrder W n f:=fun n=>gnc_actual_time_flat_weakens f W n (n+1) (Nat.le_succ _) (h n)
   have eq:=gnc_actual_periodic_minus_same_time_zero_is_radially_flat W wo f time flat 1 u uw ur 0 (by decide)
   change f u-f (gncActualGaussianEraseTime u)=0 at eq
   rw [eu] at eq
   exact sub_eq_zero.mp eq
 have a:=got (fun v=>g v 2 2) (fun n=>(js n).pF)
 have b:=got (fun v=>g v 2 3) (fun n=>(js n).qF)
 have c:=got (fun v=>g v 3 3) (fun n=>(js n).sF)
 obtain ⟨_,_,_,repr,_,_⟩:=norm
 have sy(v:SpaceTimeModel)(hv:v∈W):g v 3 2=g v 2 3:=by
   have eq:g v= _:=(repr hv).symm
   rw [eq];rfl
 have ew:actualNHReferenceRadialScaleCL 0 z∈W:=by
   rw [←eu,gnc_actual_gaussian_erase_time_is_original_shift]
   exact time u uw _
 fin_cases i <;> fin_cases j
 · exact a
 · exact b
 · change g u 3 2=g (actualNHReferenceRadialScaleCL 0 z) 3 2
   rw [sy u uw,sy _ ew];exact b
 · exact c
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_normalized_Gaussian_screen_at_every_material_time_is_the_same_time_zero_metric_of_the_same_collar_label
