import C30RSeatEndsTheCommonMetricReadByEveryPhysicalNormalizedExtremeAnnulusIsPreciselyTheExplicitStaticTimeAndCorotatingAngularModelOfItsOwnOriginalScreenAtEveryGenuineLaunchPoint
import C30RSeatEndsTheTrueOriginalStationaryKillingVectorInEveryDilatedCorotatingExtremeChartIsExactlyItsSmallTimeLegAndTheUnalteredPhysicalAngularVelocityWithNoRadialTerm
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


private theorem actualRankOneMetricOnTrueExtremeCoordinates (G:Cov2)(z:E)
 (g:Y→L[ℝ]Y→L[ℝ]ℝ)(Γ r:ℝ)(W V:Y)
 (paid:∀i j:Ix4,G z i j=actualNHDegenerateStaticTimeModel g Γ r W (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j)))
 (H lmb:ℝ):
 let ξ:=V.1 • eAxis 2+V.2 • eAxis 3
 let norm:= -(chartB G z ξ ξ)
 let c:=lmb*(2-lmb*norm)/(1-lmb*norm)^2
 let γ':=g-c • ((g V).smulRight (g V))
 norm= -(g V V) ∧ (∀i:Ix4, let a:=originalLinearPhaseReading (eAxis i)
   chartB G z ξ (eAxis i)=g V (a.2.2+(r*a.1) • W)) ∧
 ∀i j:Ix4,H*(G z i j-c*chartB G z ξ (eAxis i)*chartB G z ξ (eAxis j))=
  actualNHDegenerateStaticTimeModel (H • γ') (H*Γ) r W (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j)):=by
 intro ξ norm c γ'
 have ax(i j:Ix4):chartB G z (eAxis i) (eAxis j)=G z i j:=by rw [chartB_eval];simp [eAxis]
 have basis2:originalLinearPhaseReading (eAxis 2)=(0,0,(1,0)):=by ext <;>simp [originalLinearPhaseReading,chargedGaussianAngleProjection,axisRead,eAxis]
 have basis3:originalLinearPhaseReading (eAxis 3)=(0,0,(0,1)):=by ext <;>simp [originalLinearPhaseReading,chargedGaussianAngleProjection,axisRead,eAxis]
 have expV:V.1 • ((1,0):Y)+V.2 • ((0,1):Y)=V:=by ext <;>simp
 have row(i:Ix4):
  chartB G z ξ (eAxis i)=g V ((originalLinearPhaseReading (eAxis i)).2.2+(r*(originalLinearPhaseReading (eAxis i)).1) • W):=by
   dsimp only [ξ]
   simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ax,paid,basis2,basis3,actualNHDegenerateStaticTimeModel,mul_zero,zero_mul,zero_div,zero_smul,add_zero,zero_add]
   have h:=congrArg (fun v:Y=>g v ((originalLinearPhaseReading (eAxis i)).2.2+(r*(originalLinearPhaseReading (eAxis i)).1) • W)) expV
   simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at h
   linear_combination h
 have lin:(chartB G z ξ) ξ=g V V:=by
   change (chartB G z ξ) (V.1 • eAxis 2+V.2 • eAxis 3)=_
   simp only [map_add,map_smul,smul_eq_mul,row,basis2,basis3,mul_zero,zero_smul,add_zero]
   simpa only [map_add,map_smul,smul_eq_mul] using congrArg (g V) expV
 refine ⟨congrArg Neg.neg lin,row,?_⟩
 intro i j
 rw [paid,row,row]
 simp only [γ',actualNHDegenerateStaticTimeModel,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
 ring
theorem the_same_true_degenerate_corotating_limiting_metric_has_the_actual_original_stationary_covector_and_its_rank_one_deformation_changes_only_the_same_angular_metric_and_the_common_scale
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
 (i:C)(z:E)(rp:0<axisRead 1 z)(own:chargedGaussianAngleProjection z∈Metric.ball (chartAt Y i i) (A i).d) (Y₀:Y)(h lmb:ℝ):

 let g:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (chargedGaussianAngleProjection z))
 let γ:=Γ ((chartAt Y i).symm (chargedGaussianAngleProjection z))
 let r:=axisRead 1 z
 let w:=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chargedGaussianAngleProjection z)
 let G:=actualCorotatingLimitingMetric A Γ W Φ i
 let ξ:=Y₀.1 • eAxis 2+Y₀.2 • eAxis 3
 let f:= -(chartB G z ξ ξ)
 let c:=lmb*(2-lmb*f)/(1-lmb*f)^2
 let glmb:=g-c • ((g Y₀).smulRight (g Y₀))
 f= -(g Y₀ Y₀) ∧ f≤0 ∧ (∀n:Ix4,let a:=originalLinearPhaseReading (eAxis n)
   chartB G z ξ (eAxis n)=g Y₀ (a.2.2+(r*a.1) • w)) ∧
 ∀a b:Ix4,h*(G z a b-c*chartB G z ξ (eAxis a)*chartB G z ξ (eAxis b))=
  actualNHDegenerateStaticTimeModel (h • glmb) (h*γ) r w (originalLinearPhaseReading (eAxis a)) (originalLinearPhaseReading (eAxis b)):=by
 intro g γ r w G ξ f c glmb
 have eq:=actualRankOneMetricOnTrueExtremeCoordinates G z g γ r w Y₀
   (the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i z rp own) h lmb
 refine ⟨eq.1,?_,eq.2⟩
 rw [show f= -(g Y₀ Y₀) from eq.1]
 apply neg_nonpos.mpr
 let y:=chargedGaussianAngleProjection z
 let q:=chargedGaussianAngleInjection y
 have co:actualSingleNullCollarRead q=(0,0,y):=by
   ext <;>simp [q,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
 have qt:q∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,co]
   have d0:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
   exact ⟨⟨neg_lt_zero.mpr d0,d0⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall own)⟩
 obtain ⟨ha,hd⟩:=(owns i).1.2.2.2.2.2 q qt
 let α:=(A i).A.a q; let β:=(A i).A.b q; let δ:=(A i).A.c q
 change 0<α at ha;change 0<α*δ-β^2 at hd
 change 0≤originalChargedAngularGram (A i).A q Y₀ Y₀
 rw [originalChargedAngularGram_apply]
 change 0≤α*Y₀.1*Y₀.1+β*(Y₀.1*Y₀.2+Y₀.2*Y₀.1)+δ*Y₀.2*Y₀.2
 apply (mul_nonneg_iff_of_pos_left ha).mp
 nlinarith only [sq_nonneg (α*Y₀.1+β*Y₀.2),mul_nonneg hd.le (sq_nonneg Y₀.2)]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_true_degenerate_corotating_limiting_metric_has_the_actual_original_stationary_covector_and_its_rank_one_deformation_changes_only_the_same_angular_metric_and_the_common_scale
