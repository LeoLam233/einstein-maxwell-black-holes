import C30RSeatEndsEveryHarmonicScalarOnTheActualCompactOriginalChargedHorizonHasZeroTrueAngularDerivativeAndIsConstantOnItsOwnConnectedMaterialLabelR3
import C30RSeatEndsTheGenuineMetricGradientDensityOfAScalarOnThePhysicalAngularZeroSectionHasTheSameDivergenceAsItsLiteralFourDimensionalGaussianWriterR2
open Set Function Filter MeasureTheory
open scoped Topology Manifold BigOperators ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S : Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]

/-- The density-valued coordinate divergence here is the same native
Borel-volume tested divergence; it equals ρ times the material scalar Laplacian. -/
theorem the_actual_charged_angular_laplacian_of_a_smooth_scalar_in_its_unchanged_Gaussian_room_is_the_divergence_of_its_genuine_metric_gradient_density
 {U:Set E}(A:ActualSmoothNHWrittenData U)(op:IsOpen U)(B:Set Y)(bo:IsOpen B)
 (axis:MapsTo chargedGaussianAngleInjection B U)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f U)(g:Y→ℝ)
 (val:∀y∈B,g y=f (chargedGaussianAngleInjection y)):
 let L:=chargedGaussianAngleInjection
 let p:=fun k=>originalNHNativeAngularDerivative k f
 let h:=fun i j (z:E)=>actualNHScreenInverse A.a A.b A.c z i j
 let hs:=originalNHNativeCovectorDerivative A p
 let rho:=actualNHScreenDensity A.a A.b A.c
 ∀y∈B,(∑i:Fin 2,fderiv ℝ (actualNativeHarmonicScalarFlux A g i) y (trueChargedAngularBasis i))=
   rho (L y)*(∑i:Fin 2,∑j:Fin 2,h i j (L y)*hs i j (L y)):=by
 intro L p h hs rho y hy
 let x:=L y
 have hx:x∈U:=axis hy
 let v:=originalNHNativeRaised A p
 let m:=fun (i:Fin 2) z=>(rho z*h i 0 z)*p 0 z+(rho z*h i 1 z)*p 1 z
 have id(i:Fin 2):m i=(fun z=>rho z*v i z):=by
   funext z;change (rho z*h i 0 z)*p 0 z+(rho z*h i 1 z)*p 1 z=rho z*(∑k:Fin 2,h i k z*p k z)
   rw [Fin.sum_univ_two];ring
 have ps(k:Fin 2):DifferentiableAt ℝ (p k) x:=((actual_chartPartial_smoothCoefficients f U op fs (actualNHScreenIx k)).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have flux:=the_divergence_of_the_genuine_angular_gradient_density_can_be_read_from_any_smooth_original_gaussian_scalar_agreeing_on_that_same_zero_section A op B bo axis f fs g val y hy
 have law:=(the_true_measured_divergence_of_an_original_raised_screen_one_form_is_its_own_unweighted_coordinate_flux A op x hx p ps).2.2
 change _=originalNHNativeAngularDerivative 0 (m 0) x+originalNHNativeAngularDerivative 1 (m 1) x at flux
 rw [id 0,id 1] at flux
 exact flux.trans (by simpa only [Fin.sum_univ_two] using law)

/-- Compact Stokes on the genuine physical metric, not a maximum principle
assumed as an additional field of the horizon atlas. -/
theorem on_the_same_counted_compact_physical_angular_component_a_nonnegative_native_scalar_Laplacian_forces_its_own_gradient_divergence_and_differential_to_vanish
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (physical:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))
 (f:C→ℝ)(fs:ContMDiff PC RModel ∞ f):
 let c:=fun i:C=>chartAt Y i;let O:=fun i:C=>Metric.ball (c i i) (A i).d
 let g:=fun i:C=>f ∘ (c i).symm
 let F:=fun i k=>actualNativeHarmonicScalarFlux (A i).A (g i) k
 (∀i y,y∈O i→0≤∑k:Fin 2,fderiv ℝ (F i k) y (trueChargedAngularBasis k))→
 (∀i y,y∈O i→(∑k:Fin 2,fderiv ℝ (F i k) y (trueChargedAngularBasis k))=0) ∧
 (∀i y,y∈O i→fderiv ℝ (g i) y=0):=by
 intro c O g F nonneg
 let L:=chargedGaussianAngleInjection
 let ρ:=fun i y=>actualNHScreenDensity (A i).A.a (A i).A.b (A i).A.c (L y)
 let v:=fun i y=>nativeMetricDensityGradient (A i).A (g i) y
 let b:=trueChargedAngularBasis
 let div:=fun (W:C→Fin 2→Y→ℝ) i y=>∑k:Fin 2,fderiv ℝ (W i k) y (b k)
 have tar(i:C){y:Y}(hy:y∈O i):y∈(c i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have amem(i:C){y:Y}(hy:y∈O i):L y∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=by
   have kk:actualSingleNullCollarRead (L y)=(0,0,y):=by ext <;> simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
   have pos:0<(A i).δ:=(A i).positive.1.trans_le (A i).width
   rw [originalChargedGaussianWrittenRoom,Set.mem_preimage,kk]
   exact ⟨⟨neg_lt_zero.mpr pos,pos⟩,mem_univ _,(A i).ball (Metric.ball_subset_closedBall hy)⟩
 have reg(i:C){y:Y}(hy:y∈O i):ContDiffAt ℝ ∞ (g i) y:=
   contMDiffAt_iff_contDiffAt.mp ((fs _).comp y ((contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt ((c i).open_target.mem_nhds (tar i hy))))
 have openG(i:C):IsOpen (originalChargedGaussianWrittenRoom (A i).δ (A i).O):=by
   exact (isOpen_Ioo.prod (isOpen_univ.prod (A i).op)).preimage actualSingleNullCollarRead.continuous
 have sf(i:C)(k:Fin 2){y:Y}(hy:y∈O i):ContDiffAt ℝ ∞ (F i k) y:=by
   let h:=(A i).A
   have ax:L y∈originalChargedGaussianWrittenRoom (A i).δ (A i).O:=amem i hy
   have r{u:E→ℝ}(s:ContDiffOn ℝ ∞ u (originalChargedGaussianWrittenRoom (A i).δ (A i).O)):ContDiffAt ℝ ∞ (fun z:Y=>u (L z)) y:=(s.contDiffAt ((openG i).mem_nhds ax)).comp y L.contDiff.contDiffAt
   have sd(k:Fin 2):ContDiffAt ℝ ∞ (fun z=>fderiv ℝ (g i) z (b k)) y:=((reg i hy).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
   have det:gncScreenDet (h.a (L y)) (h.b (L y)) (h.c (L y))≠0:=(h.positive _ ax).ne'
   have de:ContDiffAt ℝ ∞ (fun z:Y=>gncScreenDet (h.a (L z)) (h.b (L z)) (h.c (L z))) y:=((r h.aC).mul (r h.cC)).sub ((r h.bC).pow 2)
   fin_cases k
   · change ContDiffAt ℝ ∞ (fun z:Y=>actualNHScreenDensity h.a h.b h.c (L z)*((h.c (L z)*fderiv ℝ (g i) z (b 0)-h.b (L z)*fderiv ℝ (g i) z (b 1))/gncScreenDet (h.a (L z)) (h.b (L z)) (h.c (L z)))) y
     exact (r h.screen_volume_smooth).mul ((((r h.cC).mul (sd 0)).sub ((r h.bC).mul (sd 1))).div de det)
   · change ContDiffAt ℝ ∞ (fun z:Y=>actualNHScreenDensity h.a h.b h.c (L z)*((h.a (L z)*fderiv ℝ (g i) z (b 1)-h.b (L z)*fderiv ℝ (g i) z (b 0))/gncScreenDet (h.a (L z)) (h.b (L z)) (h.c (L z)))) y
     exact (r h.screen_volume_smooth).mul ((((r h.aC).mul (sd 1)).sub ((r h.bC).mul (sd 0))).div de det)
 obtain ⟨X,frame⟩:=every_actual_smooth_angular_scalar_has_one_intrinsic_gradient_with_the_true_reads_in_the_same_native_horizon_rooms A f fs
 have flux(i x:C)(hx:x∈(c i).source)(hy:(c i) x∈O i):
     ρ i ((c i) x) • (mfderiv PC PC (c i) x) (X x)=(F i 0 ((c i) x),F i 1 ((c i) x)):=by
   rw [frame i x hx hy];rfl
 have kill:=the_intrinsic_native_metric_density_of_the_same_actual_counted_horizon_applies_compact_Stokes_to_an_arbitrary_single_physical_tangent_current A X F (fun i k y hy=>(sf i k hy).contDiffWithinAt) flux nonneg
 exact ⟨kill,any_smooth_scalar_with_vanishing_native_gradient_density_divergence_on_the_actual_compact_charged_horizon_has_zero_differential_in_all_its_original_angular_rooms A physical f fs kill⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_charged_angular_laplacian_of_a_smooth_scalar_in_its_unchanged_Gaussian_room_is_the_divergence_of_its_genuine_metric_gradient_density
#print axioms EMClassification.C30RSeatEnds.on_the_same_counted_compact_physical_angular_component_a_nonnegative_native_scalar_Laplacian_forces_its_own_gradient_divergence_and_differential_to_vanish
