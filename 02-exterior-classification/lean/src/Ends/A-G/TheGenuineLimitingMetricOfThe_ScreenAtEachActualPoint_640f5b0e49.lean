import C30RSeatEndsTheCommonMetricReadByEveryPhysicalNormalizedExtremeAnnulusIsPreciselyTheExplicitStaticTimeAndCorotatingAngularModelOfItsOwnOriginalScreenAtEveryGenuineLaunchPoint
import C30RTod5TheSamePhysicalDegenerateStationaryMetricSuppliesItsExactDensityAndBothNativeConormalColumnsR3
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "D" => originalNHNativeAngularDerivative
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]

local notation "Z" => actualNHSpacetimePhase Y


private theorem originalLinearPhaseAtTheFourNativeAxes (i:Ix4):
 originalLinearPhaseReading (eAxis i)=
 (![ (1,0,(0,0)),(0,1,(0,0)),(0,0,(1,0)),(0,0,(0,1)) ]:Ix4→Z) i:=by
 fin_cases i <;>ext <;>simp [originalLinearPhaseReading,chargedGaussianAngleProjection,axisRead,eAxis]

private theorem genuineChargedScreenAsStationaryMatrix (a b c Γ r:ℝ)(w:Y)(g:Y→L[ℝ]Y→L[ℝ]ℝ)
 (read:∀u v:Y,g u v=a*u.1*v.1+b*(u.1*v.2+u.2*v.1)+c*u.2*v.2)(i j:Ix4):
 actualNHDegenerateStaticTimeModel g Γ r w (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j))=
 c30rTod5DegenerateStationaryPhysicalMatrix Γ r !![a,b;b,c] ![w.1,w.2] 0 i j:=by
 rw [originalLinearPhaseAtTheFourNativeAxes,originalLinearPhaseAtTheFourNativeAxes]
 fin_cases i <;>fin_cases j <;>
  simp [actualNHDegenerateStaticTimeModel,read,c30rTod5DegenerateStationaryPhysicalMatrix,
     c30rTod5DegenerateStationaryShear,c30rTod5DegenerateStationaryDiagonal,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_four] <;> ring

theorem the_limiting_original_four_metric_on_the_true_scaled_corotating_gaussian_annulus_has_exactly_minus_Gamma_squared_times_its_original_screen_determinant
 [PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (radial:OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ)(W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (read:∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(init:∀x,Φ (x,0)=x)
 (ic:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))
 (inv:∀s y,Γ (Φ (y,s))=Γ y)
 (iso:∀s x,∀u v:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x u) (mfderiv PC PC (fun z=>Φ (z,s)) x v)=actualOriginalChargedTangentGram A x u v)
 (static:OriginalActualCorotatingChargedGaussianMetric A Γ Φ)
 (i:C)(z:E)(rp:0<axisRead 1 z)(own:chargedGaussianAngleProjection z∈Metric.ball (chartAt Y i i) (A i).d):
 let q:=chargedGaussianAngleInjection (chargedGaussianAngleProjection z)
 let γ:=(Γ ((chartAt Y i).symm (chargedGaussianAngleProjection z)))
 let f:=(A i).A
 let det:=f.a q*f.c q-(f.b q)^2
 (actualCorotatingLimitingMetric A Γ W Φ i z).det= -γ^2*det ∧ 0<det ∧
  (actualCorotatingLimitingMetric A Γ W Φ i z).det<0:=by
 intro q γ f det
 let y:=chargedGaussianAngleProjection z
 let r:=axisRead 1 z
 let w:=chargedNativePhysicalDriftVector f (Γ ∘ (chartAt Y i).symm) y
 have co:actualSingleNullCollarRead q=(0,0,y):=by
   ext <;>simp [q,y,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
 have qt:q∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,co]
   have d0:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
   exact ⟨⟨neg_lt_zero.mpr d0,d0⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall own)⟩
 have pos:0<det:=((owns i).1.2.2.2.2.2 q qt).2
 let B:Matrix (Fin 2) (Fin 2) ℝ:=!![f.a q,f.b q;f.b q,f.c q]
 have debt:B.det=det:=by simp [B,Matrix.det_fin_two,det,pow_two]
 have equiv:actualCorotatingLimitingMetric A Γ W Φ i z=c30rTod5DegenerateStationaryPhysicalMatrix γ r B ![w.1,w.2] 0:=by
   ext a b
   rw [the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i z rp own a b]
   apply genuineChargedScreenAsStationaryMatrix
   intro u v
   rw [originalChargedAngularGram_apply]
   rfl
 have exactDet:=(c30rTod5_the_same_degenerate_stationary_matrix_has_its_true_volume_and_exact_time_and_radial_inverse_columns γ r B ![w.1,w.2] 0 (gp _) rp (debt.symm ▸ pos)).1
 rw [equiv,exactDet,debt]
 exact ⟨rfl,pos,mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (show 0<γ from gp _))) pos⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_limiting_original_four_metric_on_the_true_scaled_corotating_gaussian_annulus_has_exactly_minus_Gamma_squared_times_its_original_screen_determinant
