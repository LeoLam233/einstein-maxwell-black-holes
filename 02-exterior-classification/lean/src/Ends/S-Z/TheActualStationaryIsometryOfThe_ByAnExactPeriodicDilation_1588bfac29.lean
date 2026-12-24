import C30RSeatEndsEachFixedTimeOfTheActualPeriodicAngularMotionOccursAtEveryStepOfOnePositiveVanishingDilationWithExactlyThatSameAngularMap
import C30RSeatEndsTheEightFieldsProducedByTheSameDegenerateOriginalCountedMaterialArmSatisfyTheActualFullEinsteinMaxwellNearHorizonSystemAsItsOwnMetricAndFieldLimitR4
import C30RSeatEndsTheTwoChartsOfTheSameNonmaterialGaussianArmHaveAnActualSmoothAllClockAngularTransitionOnTheClosedQuadrantWithTheCorrectInverseAndTripleLawR3
open Set Filter Function Topology
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

private theorem samePhysicalChartB(B:MetricField M)(Y:E→M)(z u v:E):
 chartB (restMassActualNativeSpacetimeTensorPull Y B) z u v=
 B (Y z) (mfderiv NativeSpaceTimeModel STModel Y z u) (mfderiv NativeSpaceTimeModel STModel Y z v):=by
 rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
 simp only [map_sum,map_smul,sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,chartB_axes]
 rfl

private theorem sameWrittenComposition (Y:E→M)(B:MetricField M)(V:E→E)(x:E)
 (ym:MDifferentiableAt NativeSpaceTimeModel STModel Y (V x))(vd:DifferentiableAt ℝ V x):
 restMassActualNativeSpacetimeTensorPull (Y∘V) B x=actualCoordinatePull V (restMassActualNativeSpacetimeTensorPull Y B) x:=by
 ext i j
 rw [actual_coordinatePull_chartB V _ x vd,samePhysicalChartB]
 change B ((Y∘V) x) (mfderiv NativeSpaceTimeModel STModel (Y∘V) x (eAxis i)) (mfderiv NativeSpaceTimeModel STModel (Y∘V) x (eAxis j))=_
 rw [mfderiv_comp x ym (mdifferentiableAt_iff_differentiableAt.mpr vd),mfderiv_eq_fderiv]
 rfl

private theorem samePhysicalGerm (j k:E→M)(B:MetricField M)(p:E)(eq:j=ᶠ[𝓝 p]k):
 restMassActualNativeSpacetimeTensorPull j B p=restMassActualNativeSpacetimeTensorPull k B p:=by
 have hd:=eq.mfderiv_eq (I:=NativeSpaceTimeModel) (I':=STModel)
 ext i q
 change B (j p) (mfderiv NativeSpaceTimeModel STModel j p (eAxis i)) (mfderiv NativeSpaceTimeModel STModel j p (eAxis q))=
    B (k p) (mfderiv NativeSpaceTimeModel STModel k p (eAxis i)) (mfderiv NativeSpaceTimeModel STModel k p (eAxis q))
 rw [hd,eq.self_of_nhds]
 rfl

private theorem limitChartB (V:ℕ→Cov2)(B:Cov2)(x u v:E)
 (conv:∀i j,Tendsto (fun n=>V n x i j) atTop (𝓝 (B x i j))):
 Tendsto (fun n=>chartB (V n) x u v) atTop (𝓝 (chartB B x u v)):=by
 simp only [chartB_eval]
 exact tendsto_finsetSum _ (fun i _=>tendsto_finsetSum _ (fun j _=>(conv i j).mul_const _))

/-- The time shift is ONE in the scaled chart. Physical stationarity therefore
acts for time 1/ε, with *exactly* the chosen angular map at every step.
Both convergence statements are at fixed physical chart coordinates. -/
theorem every_fixed_stationary_angular_motion_preserves_the_true_dilated_original_tensor_in_its_actual_moving_angle_room
 (j:ℝ→ℝ×C→M)(B:MetricField M)(P:StationaryFlow C)(T s δ:ℝ)
 (tp:0<T)(period:∀y,P.eval T y=y)(smooth:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
 (flow:ℝ→M→M)(fs:∀s,MDifferentiable STModel STModel (flow s))
 (move:∀r∈Ioo (-δ) δ,∀w:ℝ×C,∀t,j r (w.1+t,P.eval t w.2)=flow t (j r w))
 (keep:∀r∈Ioo (-δ) δ,∀w:ℝ×C,∀t,∀u v:TVec (j r w),
 B (flow t (j r w)) (mfderiv STModel STModel (flow t) (j r w) u) (mfderiv STModel STModel (flow t) (j r w) v)=B (j r w) u v)
 (i k:C)(p:E)(G₀ G₁:Cov2):
 let φ:=fun z:E=>originalGaussianMovingArmChange 0 s P.eval i k z+eAxis 0
 let old:=fun (y:C)(z:E)=>j (axisRead 1 z) (axisRead 0 z,(chartAt Ω y).symm (z 2,z 3))
 let g:=fun y:C=>restMassActualNativeSpacetimeTensorPull (old y) B
 (p 2,p 3)∈(chartAt Ω i).target→P.eval s ((chartAt Ω i).symm (p 2,p 3))∈(chartAt Ω k).source→axisRead 1 p∈Ioo (-δ) δ→
 (∀η∈Ioo (0:ℝ) 1,MDifferentiableAt NativeSpaceTimeModel STModel (old i) (actualNHDilation η p))→
 (∀η∈Ioo (0:ℝ) 1,MDifferentiableAt NativeSpaceTimeModel STModel (old k) (actualNHDilation η (φ p)))→
 (∀ε:ℕ→ℝ,(∀n,ε n∈Ioo (0:ℝ) 1)→Tendsto ε atTop (𝓝 0)→∀a b,Tendsto (fun n=>actualCoordinatePull (actualNHDilation (ε n)) (g i) p a b) atTop (𝓝 (G₀ p a b)))→
 (∀ε:ℕ→ℝ,(∀n,ε n∈Ioo (0:ℝ) 1)→Tendsto ε atTop (𝓝 0)→∀a b,Tendsto (fun n=>actualCoordinatePull (actualNHDilation (ε n)) (g k) (φ p) a b) atTop (𝓝 (G₁ (φ p) a b)))→
 G₀ p=actualCoordinatePull φ G₁ p:=by
 intro φ old g ht hs hr ri rk c₀ c₁
 obtain ⟨ε,ep,ez,fixed⟩:=each_true_time_of_a_periodic_material_angular_motion_is_exactly_the_angular_step_of_a_positive_vanishing_sequence_of_spacetime_dilations P T tp period s
 let α:=fun z:E=>(z 2,z 3)
 let L:=fun n=>actualNHDilation (ε n)
 have ac:Continuous α:=(axisRead 2).continuous.prodMk (axisRead 3).continuous
 have pg(z:E):axisRead 0 (φ z)=axisRead 0 z+1 ∧ axisRead 1 (φ z)=axisRead 1 z ∧
      α (φ z)=chartAt Ω k (P.eval s ((chartAt Ω i).symm (α z))):=by
   have ⟨t,r,w⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position 0 s P.eval i k z
   simp only [zero_mul,Real.exp_zero,one_mul,div_one] at t r
   refine ⟨?_,?_,?_⟩
   · change (originalGaussianMovingArmChange 0 s P.eval i k z+eAxis 0) 0=_;simp [t,axisRead,eAxis]
   · change (originalGaussianMovingArmChange 0 s P.eval i k z+eAxis 0) 1=_;simp [r,axisRead,eAxis]
   · change ((originalGaussianMovingArmChange 0 s P.eval i k z+eAxis 0) 2,(originalGaussianMovingArmChange 0 s P.eval i k z+eAxis 0) 3)=_
     simpa [eAxis] using w
 have ang:ContinuousAt (fun z:E=>P.eval s ((chartAt Ω i).symm (α z))) p:=by
   have h:ContinuousAt (chartAt Ω i).symm (α p):=(chartAt Ω i).symm.continuousOn.continuousAt ((chartAt Ω i).open_target.mem_nhds ht)
   have ps:Continuous (P.eval s):=smooth.continuous.comp (continuous_const.prodMk continuous_id)
   exact ps.continuousAt.comp (h.comp_of_eq (ac.continuousAt : ContinuousAt α p) rfl)
 have shr(n:ℕ)(z:E)(hz:axisRead 1 z∈Ioo (-δ) δ):axisRead 1 (L n z)∈Ioo (-δ) δ:=by
   obtain ⟨_,r,_,_⟩:=actualNH_same_native_dilation_axis_reads (ε n) z
   change axisRead 1 (actualNHDilation (ε n) z)∈_;rw [r]
   apply abs_lt.mp;rw [abs_mul,abs_of_pos (ep n).1]
   exact ((mul_le_mul_of_nonneg_right (ep n).2.le (abs_nonneg _)).trans (le_of_eq (one_mul _))).trans_lt (abs_lt.mpr hz)
 have germ(n:ℕ):((old k ∘ L n) ∘ φ)=ᶠ[𝓝 p](flow (ε n)⁻¹ ∘ (old i ∘ L n)):=by
   filter_upwards [ang.eventually ((chartAt Ω k).open_source.mem_nhds hs),(axisRead 1).continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hr)] with z hq hz
   obtain ⟨ot,orad,oa,ob⟩:=actualNH_same_native_dilation_axis_reads (ε n) z
   obtain ⟨nt,nrad,na,nb⟩:=actualNH_same_native_dilation_axis_reads (ε n) (φ z)
   have oo:α (L n z)=α z:=Prod.ext oa ob
   have nn:α (L n (φ z))=chartAt Ω k (P.eval s ((chartAt Ω i).symm (α z))):=(Prod.ext na nb).trans (pg z).2.2
   have rt:axisRead 1 (L n (φ z))=axisRead 1 (L n z):=by rw [nrad,orad,(pg z).2.1]
   have tt:axisRead 0 (L n (φ z))=axisRead 0 (L n z)+(ε n)⁻¹:=by rw [nt,ot,(pg z).1];ring
   change j (axisRead 1 (L n (φ z))) (axisRead 0 (L n (φ z)),(chartAt Ω k).symm (α (L n (φ z))))=flow (ε n)⁻¹ (j (axisRead 1 (L n z)) (axisRead 0 (L n z),(chartAt Ω i).symm (α (L n z))))
   rw [nn,oo,(chartAt Ω k).left_inv hq,rt,tt,←fixed n]
   exact move _ (shr n z hz) (axisRead 0 (L n z),(chartAt Ω i).symm (α z)) _
 have sm:=the_native_time_dependent_normal_and_angular_transition_on_an_entire_common_arm_is_jointly_smooth_even_at_the_missing_corner 0 P.eval smooth i k (s,p) ht hs
 have inc:ContDiff ℝ ∞ (fun z:E=>(s,z)):=contDiff_const.prodMk contDiff_id
 have ph:DifferentiableAt ℝ φ p:=((sm.comp p inc.contDiffAt).differentiableAt (by simp)).add_const _
 have ld(n:ℕ)(x:E):DifferentiableAt ℝ (L n) x:=by
   have eq:(fun z:E=>gncActualFourQuadrantBoostCL (ε n)⁻¹ z)=L n:=funext (gnc_actual_four_quadrant_boost_is_same_linear_map _)
   rw [←eq];exact (gncActualFourQuadrantBoostCL _).differentiableAt
 have transfer(n:ℕ)(a b:Ix4):actualCoordinatePull (L n) (g i) p a b=
   chartB (actualCoordinatePull (L n) (g k)) (φ p) (fderiv ℝ φ p (eAxis a)) (fderiv ℝ φ p (eAxis b)):=by
   let v:=old i ∘ L n
   have rd:=(ri _ (ep n)).comp p (mdifferentiableAt_iff_differentiableAt.mpr (ld n p))
   have na:restMassActualNativeSpacetimeTensorPull (flow (ε n)⁻¹ ∘ v) B p=restMassActualNativeSpacetimeTensorPull v B p:=by
     ext l m
     change B ((flow (ε n)⁻¹ ∘ v) p) (mfderiv NativeSpaceTimeModel STModel (flow (ε n)⁻¹ ∘ v) p (eAxis l)) (mfderiv NativeSpaceTimeModel STModel (flow (ε n)⁻¹ ∘ v) p (eAxis m))=_
     rw [mfderiv_comp p (fs _ _) rd]
     exact keep _ (shr n p hr) (axisRead 0 (L n p),(chartAt Ω i).symm (α (L n p))) (ε n)⁻¹ _ _
   have eq:=samePhysicalGerm _ _ B p (germ n)
   have cg:=sameWrittenComposition (old k ∘ L n) B φ p ((rk _ (ep n)).comp _ (mdifferentiableAt_iff_differentiableAt.mpr (ld n _))) ph
   have ca:=sameWrittenComposition (old i) B (L n) p (ri _ (ep n)) (ld n _)
   have cb:=sameWrittenComposition (old k) B (L n) (φ p) (rk _ (ep n)) (ld n _)
   have ev:=congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A a b) (ca.symm.trans (na.symm.trans (eq.symm.trans cg)))
   change actualCoordinatePull (L n) (g i) p a b=actualCoordinatePull φ (restMassActualNativeSpacetimeTensorPull (old k ∘ L n) B) p a b at ev
   rw [actual_coordinatePull_chartB φ _ _ ph,chartB_eval,cb] at ev
   simpa only [chartB_eval,g] using ev
 ext a b
 rw [actual_coordinatePull_chartB φ _ _ ph]
 apply tendsto_nhds_unique_of_eventuallyEq (c₀ ε ep ez a b) (limitChartB (fun n=>actualCoordinatePull (L n) (g k)) G₁ (φ p) _ _ (c₁ ε ep ez))
 exact Eventually.of_forall (fun n=>transfer n a b)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_fixed_stationary_angular_motion_preserves_the_true_dilated_original_tensor_in_its_actual_moving_angle_room
