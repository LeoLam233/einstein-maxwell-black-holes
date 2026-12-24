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

/-- The coordinate change comes from the same actual angular atlas. It fixes
both Gaussian normal coordinates, and so commutes with every radial/time
dilation, including for an unbounded time factor. Both tensor limits are
the original physical field pullbacks; no equality of their limiting slots
or Jacobian on overlaps is an input. -/
theorem the_two_original_angular_charts_of_one_material_Gaussian_receive_the_same_limiting_spacetime_tensor_on_every_genuine_overlap_without_assuming_its_gluing
 (j:ℝ→ℝ×C→M)(B:MetricField M)(i k:C)(p:E)(ε:ℕ→ℝ)(G₀ G₁:Cov2):
 let Φ:=originalGaussianMovingArmChange 0 0 (fun (_:ℝ)(u:C)=>u) i k
 let old:=fun (y:C)(z:E)=>j (axisRead 1 z) (axisRead 0 z,(chartAt Ω y).symm (z 2,z 3))
 let L:=fun n=>actualNHDilation (ε n)
 let g:=fun y:C=>restMassActualNativeSpacetimeTensorPull (old y) B
 (p 2,p 3)∈(chartAt Ω i).target→(chartAt Ω i).symm (p 2,p 3)∈(chartAt Ω k).source→
 (∀n,MDifferentiableAt NativeSpaceTimeModel STModel (old i) (L n p))→
 (∀n,MDifferentiableAt NativeSpaceTimeModel STModel (old k) (L n (Φ p)))→
 (∀a b,Tendsto (fun n=>actualCoordinatePull (L n) (g i) p a b) atTop (𝓝 (G₀ p a b)))→
 (∀a b,Tendsto (fun n=>actualCoordinatePull (L n) (g k) (Φ p) a b) atTop (𝓝 (G₁ (Φ p) a b)))→
 G₀ p=actualCoordinatePull Φ G₁ p:=by
 intro Φ old L g ht hs ro rn c₀ c₁
 let α:=fun z:E=>(z 2,z 3)
 have ac:Continuous α:=(axisRead 2).continuous.prodMk (axisRead 3).continuous
 have hread(z:E):axisRead 0 (Φ z)=axisRead 0 z ∧ axisRead 1 (Φ z)=axisRead 1 z ∧ α (Φ z)=
   chartAt Ω k ((chartAt Ω i).symm (α z)):=by
   change (Φ z) 0=z 0 ∧ (Φ z) 1=z 1 ∧ _
   simpa only [Φ,α,zero_mul,Real.exp_zero,one_mul,div_one] using
     actual_material_arm_change_has_its_literal_four_columns_of_position 0 0 (fun (_:ℝ)(u:C)=>u) i k z
 have ang:ContinuousAt (fun z:E=>(chartAt Ω i).symm (α z)) p:=
   by
   have h : ContinuousAt (chartAt Ω i).symm (α p) := (chartAt Ω i).symm.continuousOn.continuousAt ((chartAt Ω i).open_target.mem_nhds ht)
   exact h.comp_of_eq (ac.continuousAt : ContinuousAt α p) rfl
 have germ(n:ℕ):old i ∘ (L n)=ᶠ[𝓝 p](old k ∘ (L n)) ∘ Φ:=by
   filter_upwards [ang.eventually ((chartAt Ω k).open_source.mem_nhds hs)] with z hz
   obtain ⟨ot,orad,oa,ob⟩:=actualNH_same_native_dilation_axis_reads (ε n) z
   obtain ⟨nt,nrad,na,nb⟩:=actualNH_same_native_dilation_axis_reads (ε n) (Φ z)
   have oa':α (L n z)=α z:=Prod.ext oa ob
   have na':α (L n (Φ z))=chartAt Ω k ((chartAt Ω i).symm (α z)):= (Prod.ext na nb).trans (hread z).2.2
   change j (axisRead 1 (L n z)) (axisRead 0 (L n z),(chartAt Ω i).symm (α (L n z)))=
       j (axisRead 1 (L n (Φ z))) (axisRead 0 (L n (Φ z)),(chartAt Ω k).symm (α (L n (Φ z))))
   rw [oa',na',(chartAt Ω k).left_inv hz,orad,ot,nrad,nt,(hread z).1,(hread z).2.1]
 have P:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>z.2):=contMDiff_snd
 have sm:=the_native_time_dependent_normal_and_angular_transition_on_an_entire_common_arm_is_jointly_smooth_even_at_the_missing_corner 0 (fun (_:ℝ)(u:C)=>u) P i k (0,p) ht hs
 have insert0: ContDiff ℝ ∞ (fun z:E=>((0:ℝ),z)):=contDiff_const.prodMk contDiff_id
 have ph:DifferentiableAt ℝ Φ p:=(sm.comp p insert0.contDiffAt).differentiableAt (by simp)
 have ld(n:ℕ)(x:E):DifferentiableAt ℝ (L n) x:=by
   have eq:(fun z:E=>gncActualFourQuadrantBoostCL (ε n)⁻¹ z)=L n:=funext (gnc_actual_four_quadrant_boost_is_same_linear_map _)
   rw [←eq];exact (gncActualFourQuadrantBoostCL _).differentiableAt
 have transfer(n:ℕ)(a b:Ix4):actualCoordinatePull (L n) (g i) p a b=
   chartB (actualCoordinatePull (L n) (g k)) (Φ p) (fderiv ℝ Φ p (eAxis a)) (fderiv ℝ Φ p (eAxis b)):=by
   have eq:=samePhysicalGerm _ _ B p (germ n)
   have cg:=sameWrittenComposition (old k ∘ (L n)) B Φ p ((rn n).comp _ (mdifferentiableAt_iff_differentiableAt.mpr (ld n _))) ph
   have ca:=sameWrittenComposition (old i) B (L n) p (ro n) (ld n _)
   have cb:=sameWrittenComposition (old k) B (L n) (Φ p) (rn n) (ld n _)
   have ev:=congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A a b) (ca.symm.trans (eq.trans cg))
   change actualCoordinatePull (L n) (g i) p a b=actualCoordinatePull Φ (restMassActualNativeSpacetimeTensorPull (old k ∘ (L n)) B) p a b at ev
   rw [actual_coordinatePull_chartB Φ _ _ ph,chartB_eval,cb] at ev
   simpa only [chartB_eval,g] using ev
 ext a b
 rw [actual_coordinatePull_chartB Φ _ _ ph]
 apply tendsto_nhds_unique_of_eventuallyEq (c₀ a b) (limitChartB (fun n=>actualCoordinatePull (L n) (g k)) G₁ (Φ p) _ _ c₁)
 exact Eventually.of_forall (fun n=>transfer n a b)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_two_original_angular_charts_of_one_material_Gaussian_receive_the_same_limiting_spacetime_tensor_on_every_genuine_overlap_without_assuming_its_gluing
