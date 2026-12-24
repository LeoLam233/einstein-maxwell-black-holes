import C30RSeatEndsTheGenuineLimitingMetricOfTheNormalizedCorotatingEndHasTheExactNegativeFourDimensionalDeterminantOfItsOwnUndisturbedAngularScreenAtEachActualPoint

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


theorem the_true_corotating_limiting_four_metric_is_a_single_smooth_function_of_its_same_spatial_ratio_and_launch_angle_everywhere_in_that_positive_native_room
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

 (i:C):
 let B:=Metric.ball (chartAt Y i i) (A i).d
 let U:=Ioi (0:ℝ)×ˢB
 let π:=fun z:E=>(axisRead 1 z,chargedGaussianAngleProjection z)
 ∃L:(ℝ×Y)→FourMatrix,(∀a b,ContDiffOn ℝ ∞ (fun q=>L q a b) U) ∧
   (∀z∈π ⁻¹' U,actualCorotatingLimitingMetric A Γ W Φ i z=L (π z)) ∧
   ∀q∈U,(L q).det<0:=by
 intro B U π
 let e:=chartAt Y i
 let f:=(A i).A
 let IY:=chargedGaussianAngleInjection
 let g:=Γ ∘ e.symm
 let vel:=chargedNativePhysicalDriftVector f g
 let L:=fun (q:ℝ×Y)(i j:Ix4)=>actualNHDegenerateStaticTimeModel
    (originalChargedAngularGram f (IY q.2)) (g q.2) q.1 (vel q.2)
    (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j))
 have eq(z:E)(hz:π z∈U):actualCorotatingLimitingMetric A Γ W Φ i z=L (π z):=by
   ext a b
   exact the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i z hz.1 hz.2 a b
 refine ⟨L,?_,fun z hz=>eq z hz,?_⟩
 · intro a b q hq
   have chart:q.2∈e.target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hq.2))
   have gc:ContDiffAt ℝ ∞ g q.2:=contMDiffAt_iff_contDiffAt.mp
     ((gs _).comp _ ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds chart)))
   have vc:ContDiffAt ℝ ∞ vel q.2:=(the_actual_drift_norm_and_electric_read_of_one_charged_native_angular_cell_are_smooth_in_that_same_cell (A i) g q.2 gc hq.2).2.1
   have co:actualSingleNullCollarRead (IY q.2)=(0,0,q.2):=by
      ext <;>simp [IY,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   have qt:IY q.2∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
      rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,co]
      have d0:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
      exact ⟨⟨neg_lt_zero.mpr d0,d0⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall hq.2)⟩
   have op:IsOpen (originalChargedGaussianWrittenRoom (A i).δ (A i).O):=(isOpen_Ioo.prod (isOpen_univ.prod (A i).op)).preimage actualSingleNullCollarRead.continuous
   have coe(k:E→ℝ)(ks:ContDiffOn ℝ ∞ k (originalChargedGaussianWrittenRoom (A i).δ (A i).O)):ContDiffAt ℝ ∞ (fun q:ℝ×Y=>k (IY q.2)) q:=
      (ks.contDiffAt (op.mem_nhds qt)).comp q (IY.contDiff.comp contDiff_snd).contDiffAt
   have a₀:=coe f.a f.aC; have b₀:=coe f.b f.bC;have c₀:=coe f.c f.cC
   have g₀:ContDiffAt ℝ ∞ (fun q:ℝ×Y=>g q.2) q:=gc.comp q contDiffAt_snd
   have v₀:ContDiffAt ℝ ∞ (fun q:ℝ×Y=>vel q.2) q:=vc.comp q contDiffAt_snd
   let ang(k:Ix4)(p:ℝ×Y):Y:=(originalLinearPhaseReading (eAxis k)).2.2+(p.1*(originalLinearPhaseReading (eAxis k)).1) • vel p.2
   have lang(k:Ix4):ContDiffAt ℝ ∞ (ang k) q:=contDiffAt_const.add ((contDiffAt_fst.mul contDiffAt_const).smul v₀)
   have n0 : q.1≠0 := (show 0<q.1 from hq.1).ne'
   apply ContDiffAt.contDiffWithinAt
   change ContDiffAt ℝ ∞ (fun q:ℝ×Y=>_) q
   simp only [L,actualNHDegenerateStaticTimeModel,originalChargedAngularGram_apply,chargedTrueScreenG]
   change ContDiffAt ℝ ∞ (fun p:ℝ×Y=>
      g p.2*(-p.1^2*(originalLinearPhaseReading (eAxis a)).1*(originalLinearPhaseReading (eAxis b)).1+
      (originalLinearPhaseReading (eAxis a)).2.1*(originalLinearPhaseReading (eAxis b)).2.1/p.1^2)+
      (f.a (IY p.2)*(ang a p).1*(ang b p).1+
       f.b (IY p.2)*((ang a p).1*(ang b p).2+(ang a p).2*(ang b p).1)+
       f.c (IY p.2)*(ang a p).2*(ang b p).2)) q
   have a1:ContDiffAt ℝ ∞ (fun p:ℝ×Y=>(ang a p).1) q:=contDiffAt_fst.comp q (lang a)
   have a2:ContDiffAt ℝ ∞ (fun p:ℝ×Y=>(ang a p).2) q:=contDiffAt_snd.comp q (lang a)
   have b1:ContDiffAt ℝ ∞ (fun p:ℝ×Y=>(ang b p).1) q:=contDiffAt_fst.comp q (lang b)
   have b2:ContDiffAt ℝ ∞ (fun p:ℝ×Y=>(ang b p).2) q:=contDiffAt_snd.comp q (lang b)
   fun_prop (disch:=first | exact n0 | exact pow_ne_zero 2 n0 | positivity)
 · intro q hq
   let z:=originalChargedNativePhaseVector (0,q.1,q.2)
   have πz:π z=q:=by ext <;>simp [π,z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
   have sz:π z∈U:=πz.symm ▸ hq
   have d:=(the_limiting_original_four_metric_on_the_true_scaled_corotating_gaussian_annulus_has_exactly_minus_Gamma_squared_times_its_original_screen_determinant A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i z sz.1 sz.2).2.2
   rwa [eq z sz,πz] at d
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_corotating_limiting_four_metric_is_a_single_smooth_function_of_its_same_spatial_ratio_and_launch_angle_everywhere_in_that_positive_native_room
