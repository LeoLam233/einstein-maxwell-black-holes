import C30RSeatEndsEachOriginalPeriodicGaussianHalfAtAMissingBifurcationOriginReadsTheTrueEinsteinMaxwellFieldsAtEverySignedRadiusForAllPhysicalLogarithmicTimesR7
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_RADIAL_FACTOR_R6
import TOD2_CORNER_GNC_ACTUAL_ORIGINAL_ALL_PERIODIC_JETS_STEP_R4
import TOD2_CORNER_GNC_ACTUAL_SAME_FARADAY_SCREEN_SLOTS_R2
import C30RSeatEndsTheTrueMixedRicciTraceOnTheWholeTotallyGeodesicGaussianZeroSheetIsExactlyItsOwnNormalConnectionCurlWithoutChangingAffineChartsR2
import TOD4_LIE_FROM_WRITTEN_PULLBACK_R2
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- The coefficient of the physical surface gravity is removed on the
same zero sheet before doing the second real, signed division. The
three angular slots remain the original metric components themselves. -/
def ActualKappaNormalizedGaussianMetric (g:Cov2)(κ T:ℝ)(W:Set SpaceTimeModel):Prop:=
  let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
  let f₁:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
  let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
  let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
  let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
  ContDiffOn ℝ ∞ f₁ W ∧ ContDiffOn ℝ ∞ h₂ W ∧ ContDiffOn ℝ ∞ h₃ W ∧
    EqOn (gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f₁ z) h₂ h₃ p q s) g W ∧
    (∀z∈W,0<p z ∧ 0<gncScreenDet (p z) (q z) (s z)) ∧
    ∀z∈W,f₁ (z+T • eAxis 0)=f₁ z ∧ h₂ (z+T • eAxis 0)=h₂ z ∧ h₃ (z+T • eAxis 0)=h₃ z

/-- On the exact source of the periodic missing arm, identify every
radial recurrence datum with the true original field. The one input
explicitly left in the last implication is the tangential curvature of
the normal line. It is NOT silently packaged as an Einstein field
equation or replaced by a presumed bifurcation limit. -/
def OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm
    (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ T a δ:ℝ)(O:Set (ℝ×ℝ)):Prop:=
  let K:=actualSingleNullCollarRead;let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
  let F:=restMassActualNativeSpacetimeTensorPull (X∘K) H.F;let W:=K ⁻¹' (Ioo (-δ) δ×ˢ ((univ:Set ℝ)×ˢO))
  let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0);let f₁:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
  let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2);let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
  let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
  let G:=gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f₁ z) h₂ h₃ p q s
  let Z:=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F
  let η:=fun i z=>christoffel G z 0 i 0
  PhysicalPeriodicEinsteinMaxwellGaussianTube H X T a δ O ∧ ActualKappaNormalizedGaussianMetric g κ T W ∧
    (∀z∈W,EinsteinMaxwellAt G F z ∧ dTwo (dChartTwo Z z)=0) ∧
    (∀z∈W,axisRead 1 z=0→(∀i:Fin 2,Z z 0 (gncOriginalScreenAxis i)=0) ∧
      ∀i j:Ix4,gncScreenSlot i→gncScreenSlot j→christoffel G z 1 i j=0) ∧
    ((∀z∈W,axisRead 1 z=0→∀i:Ix4,gncScreenSlot i→chartPartial (η i) z 0-chartPartial (η 0) z i=0)→
      ∀n:ℕ,GNCActualJointOriginalFlat W n f₁ h₂ h₃ p q s Z)

/-- This uses the equations in the actual four dimensional chart all the
way to its ordinary material axis. It requires no extra period of the
normal connection, no completed black-hole spacetime at a missing
point, and no independent sources for the two Maxwell fields. -/
theorem every_original_periodic_missing_arm_pays_its_own_normal_curl_and_every_joint_radial_order_on_its_actual_signed_source
    (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(κ T a δ:ℝ)(O:Set (ℝ×ℝ))
    (arm:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H X κ T a δ O):
    let K:=actualSingleNullCollarRead;let Y:=X∘K
    let g:=restMassActualNativeSpacetimeTensorPull Y H.g;let F:=restMassActualNativeSpacetimeTensorPull Y H.F
    let W:=K ⁻¹' (Ioo (-δ) δ×ˢ ((univ:Set ℝ)×ˢO))
    let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
    let f₁:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
    let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
    let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
    let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
    let G:=gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f₁ z) h₂ h₃ p q s
    let Z:=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F
    (∀z∈W,axisRead 1 z=0→∀i:Ix4,gncScreenSlot i→
      chartPartial (fun u=>christoffel G u 0 i 0) z 0-chartPartial (fun u=>christoffel G u 0 0 0) z i=0) ∧
      ∀n:ℕ,GNCActualJointOriginalFlat W n f₁ h₂ h₃ p q s Z:=by
  intro K Y g F W f f₁ h₂ h₃ p q s G Z
  obtain ⟨tube,norm,pde,axis,step⟩:=arm
  obtain ⟨wo,_,_,_,gs,_,_,antisym,eq,_⟩:=tube
  obtain ⟨_,_,_,repr,pos,_⟩:=norm
  have smooth(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>G z i j) W:=
    (gs i j).congr (fun z hz=>congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i j) (repr hz))
  have sym(z:SpaceTimeModel)(i j:Ix4):G z i j=G z j i:=by fin_cases i <;> fin_cases j <;> rfl
  have det(z)(hz:z∈W):(G z).det≠0:=by
    have point:G z=g z:=repr hz
    rw [point];exact ne_of_lt (eq z hz).1
  have conn:=actual_genericChartMetricConnectionAt G W wo smooth sym det
  have first(z)(hz:z∈W)(zr:axisRead 1 z=0)(u:SpaceTimeModel):chartB G z (eAxis 0) u=u 1:=by
    have row(j:Ix4):G z 0 j=if j=1 then 1 else 0:=by
      fin_cases j
      · change axisRead 1 z*_ = _;simp [zr]
      · rfl
      · change axisRead 1 z*_ = _;simp [zr]
      · change axisRead 1 z*_ = _;simp [zr]
    rw [chartB_argLeftAxis];simp [row,mul_ite]
  have trans(z)(hz:z∈W)(zr:axisRead 1 z=0)(u:SpaceTimeModel):chartB G z u (eAxis 1)=u 0:=
    gnc_actual_radial_pair_reads_the_same_time_component _ h₂ h₃ p q s z u
  have curl(z)(hz:z∈W)(zr:axisRead 1 z=0)(i:Ix4)(hi:gncScreenSlot i):
      chartPartial (fun u=>christoffel G u 0 i 0) z 0-chartPartial (fun u=>christoffel G u 0 0 0) z i=0:=by
    have id:=the_mixed_Ricci_component_on_the_same_actual_totally_geodesic_null_sheet_is_exactly_its_own_normal_connection_curl
      W wo G conn det first trans (fun u hu ur=>(axis u hu ur).2) z hz zr i hi
    have zero(k:Fin 2):F z 0 (gncOriginalScreenAxis k)=0:=by
      have read:=congrArg Complex.re ((axis z hz zr).1 k)
      simpa [Z,gncOriginalWrittenGNCComplexPair,complexPhysicalPair,Complex.mul_re] using read
    have z₂:F z 0 2=0:=zero 0
    have z₃:F z 0 3=0:=zero 1
    have sk(i j:Ix4):F z j i= -F z i j:=congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i j) (antisym z)
    have z₀:F z 0 0=0:=by linarith only [sk 0 0]
    have zᵢ:F z i 0=0:=by
      rcases hi with rfl|rfl
      · rw [sk 0 2,z₂,neg_zero]
      · rw [sk 0 3,z₃,neg_zero]
    have zG:G z 0 i=0:=by
      rcases hi with rfl|rfl <;> change axisRead 1 z*_=0 <;> rw [zr,zero_mul]
    obtain ⟨_,inv,iv2,iv3⟩:=gnc_actual_sheet_inverse_reads_null_time_and_radial
      (fun z=> -2*κ+axisRead 1 z*f₁ z) h₂ h₃ p q s z zr (ne_of_gt (pos z hz).2)
    have iv1:((G z)⁻¹) 1 1=0:=by simpa only [show (1:Ix4)≠0 by decide,if_false] using inv 1
    have iv₂:((G z)⁻¹) 1 2=0:=iv2
    have iv₃:((G z)⁻¹) 1 3=0:=iv3
    have energy:emStress G F z 0 i=0:=by
      simp only [emStress,Fin.sum_univ_four,zG,z₀,z₂,z₃,zᵢ,iv1,iv₂,iv₃,zero_div,zero_mul,mul_zero,add_zero,zero_add,sub_zero]
    calc
      _ = ricci G z 0 i := id
      _ = 2 * emStress G F z 0 i := (pde z hz).1.1 0 i
      _ = 0 := by rw [energy,mul_zero]
  exact ⟨curl,step curl⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_original_periodic_missing_arm_pays_its_own_normal_curl_and_every_joint_radial_order_on_its_actual_signed_source
