import C30RTod5AllActualPointsOfTheSameChargedMeasuredHorizonHaveRetainedExactSmoothUniformlyEllipticAdjointRoomsR2
import C30RTod5TheLiteralOriginalAngularDivergenceOfTheKnownAdjointRowsIsExactlyThePhysicalGaussianMassEquationR4
import C30RTod5ZeroTestsAgainstAllCompactSmoothAnglesReallyForceTheSameContinuousPhysicalDivergenceToVanishAtEveryActualPointR2
import C30RTod5ALiteralOriginalAngularAreaChartTransportsItsWholeCompactPhysicalIntegralToTheTrueWrittenDensityR2
import C30RSeatEndsTheActualCountedDegenerateEinsteinMaxwellHorizonHasZeroWeightedShearAndBothZeroMagneticDefectsForEveryOriginalSolenoidalPositiveDensityOnItsOwnCompactAngleR2

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge ClassificationInput Tod3.Recovery Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "∂₀" => c30rTod5EuclideanAngularDerivative

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

/-- Weak tests were proved for all genuine Gaussian angle points. Once
the scalar is smooth, in each such room its actual divergence is
continuous and the compact-test identity gives the literal vanishing
needed by the original electrovac screen equations. -/
theorem c30rTod5_the_same_smooth_angular_density_with_all_native_weak_tests_is_solenoidal_in_every_original_gaussian_room
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (R:(i:Y)→(z:E₂)→z∈(B.B.chart i).target→C30RTod5ActualChargedAdjointRoom A B i z)
    (f:Y→ℝ)(fs:ContMDiff I₂ I₁ ∞ f)
    (weak:∀i z (Z:z∈(B.B.chart i).target) (p:E₂→ℝ),ContDiff ℝ ∞ p→HasCompactSupport p→
        tsupport p⊆(R i z Z).O→
        (∫x,f x*(c30rTod5ActualCompactAngularAreaTest B.B i
          (c30rTod5EuclideanAngularWeakOperator (R i z Z).a (R i z Z).b p)) x ∂B.μ)=0):
    ActualOriginalScreenSolenoidalDensity A f := by
  classical
  intro i y hy
  let F:=c30rTod5WriteSameProductAngle
  let K:=c30rTod5ReadSameProductAngle
  let e:=B.B.chart i
  let z:=F y
  have zv:z∈e.target:=(B.target i z).2 (show K (F y)∈_ by rw [c30rTod5_read_write_same_product_angle];exact hy)
  let r:=R i z zv
  let U:Set E₂:=r.O
  let v:=f∘e.symm
  let μ:=B.μ
  letI:IsFiniteMeasure μ:=B.finite
  have δ(x:E₂)(X:x∈e.target):0<B.B.realDensity i x:=(B.density i x X).2
  have vs:ContDiffOn ℝ ∞ v e.target:=by
    intro x X
    exact (contMDiffAt_iff_contDiffAt.mp ((fs _).comp x
      ((B.inverse i).contMDiffAt (e.open_target.mem_nhds X)))).contDiffWithinAt
  obtain ⟨g,gs,gv⟩:=r.extend v vs
  let L:=c30rTod5ActualAngularNativeDivergenceOperator r.a r.b g
  let P(k:Fin 2)(x:E₂):ℝ:=(∑l:Fin 2,r.a k l x*∂₀ l g x)+r.b k x*g x
  have Ps(k:Fin 2):ContDiff ℝ ∞ (P k):=
    (ContDiff.sum fun l _=>(r.aS k l).mul ((gs.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const)).add ((r.bS k).mul gs)
  have LC:Continuous L:=by
    change Continuous (fun x=>∑k:Fin 2,∂₀ k (P k) x)
    exact continuous_finset_sum _ (fun k _=>(((Ps k).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous)
  have volumeWeak(p:E₂→ℝ)(ps:ContDiff ℝ ∞ p)(pk:HasCompactSupport p)(pt:tsupport p⊆U):
      ∫x in U, c30rTod5EuclideanAngularWeakOperator r.a r.b p x*v x=0:=by
    let D₁:=c30rTod5EuclideanAngularWeakOperator r.a r.b p
    let q:=c30rTod5ActualCompactAngularAreaTest B.B i D₁
    have da:=c30rTod5_the_whole_adjoint_angular_test_is_smooth_and_has_no_support_beyond_its_true_compact_test r.a r.b r.aS r.bS p ps
    have kc:HasCompactSupport D₁:=pk.of_isClosed_subset isClosed_closure da.2
    have qC:Continuous q:=(c30rTod5_the_actual_compact_chart_test_is_a_continuous_linear_form_on_the_original_angular_area_L2
      B.B i μ δ D₁ da.1.continuous kc (da.2.trans (pt.trans r.actual))).1
    have Aint:=c30rTod5_the_exact_original_area_of_one_true_chart_transports_every_supported_physical_integral
      B.B μ B.area i δ (fun x=>f x*q x) (fs.continuous.mul qC).measurable (fun x X=>by
        change f x*e.source.indicator (fun y=>D₁ (e y)/B.B.realDensity i (e y)) x=0
        rw [indicator_of_notMem X,mul_zero])
    have readq(x:E₂)(X:x∈e.target):q (e.symm x)=D₁ x/B.B.realDensity i x:=by
      change e.source.indicator (fun y=>D₁ (e y)/B.B.realDensity i (e y)) (e.symm x)=_
      rw [indicator_of_mem (e.map_target X),e.right_inv X]
    have ind:U.indicator (fun x=>D₁ x*v x)=e.target.indicator (fun x=>B.B.realDensity i x*(f (e.symm x)*q (e.symm x))):=by
      funext x
      by_cases X:x∈e.target
      · rw [indicator_of_mem X,readq x X]
        have R:(B.B.realDensity i x)*(v x*(D₁ x/B.B.realDensity i x))=D₁ x*v x:=by
          field_simp [(δ x X).ne'] <;> ring
        change _=B.B.realDensity i x*(v x*(D₁ x/B.B.realDensity i x))
        rw [R]
        by_cases Y:x∈U
        · exact indicator_of_mem Y _
        · have dz:D₁ x=0:=image_eq_zero_of_notMem_tsupport (fun h=>Y (pt (da.2 h)))
          rw [indicator_of_notMem Y,dz,zero_mul]
      · rw [indicator_of_notMem X,indicator_of_notMem (fun Y=>X (r.actual Y))]
    change (∫x in U,D₁ x*v x)=0
    rw [←integral_indicator r.O.isOpen.measurableSet,ind,integral_indicator e.open_target.measurableSet,←Aint]
    exact weak i z zv p ps pk pt
  have L0:EqOn L 0 U:=by
    apply c30rTod5_the_same_continuous_angular_divergence_with_all_compact_smooth_zero_tests_vanishes_on_its_actual_open_room
      (volume:Measure E₂) U r.O.isOpen L LC
    intro p ps pk pt
    rw [c30rTod5_the_actual_compact_adjoint_tests_equal_the_true_local_written_angular_divergence
      r.a r.b r.aS r.bS U r.O.isOpen r.sym g g p gs (fun _ _=>rfl) ps pk pt]
    have hd:U.indicator (fun x=>c30rTod5EuclideanAngularWeakOperator r.a r.b p x*g x)=
        U.indicator (fun x=>c30rTod5EuclideanAngularWeakOperator r.a r.b p x*v x):=by
      funext x
      by_cases X:x∈U
      · rw [indicator_of_mem X,indicator_of_mem X,gv X]
      · rw [indicator_of_notMem X,indicator_of_notMem X]
    rw [←integral_indicator r.O.isOpen.measurableSet,hd,integral_indicator r.O.isOpen.measurableSet]
    exact volumeWeak p ps pk pt
  have next(k:Fin 2)(x:E₂)(X:x∈U):
      (fun x=>(∑l:Fin 2,r.a k l x*∂₀ l v x)+r.b k x*v x)=ᶠ[𝓝 x] P k :=by
    filter_upwards [r.O.isOpen.eventually_mem X] with w W
    have qg:v=ᶠ[𝓝 w]g:=(r.O.isOpen.eventually_mem W).mono (fun p P=>(gv P).symm)
    have same(l:Fin 2):∂₀ l v w=∂₀ l g w:=by
      change (fderiv ℝ v w) (knActualAngularAxis l)=(fderiv ℝ g w) (knActualAngularAxis l)
      rw [qg.fderiv_eq (𝕜:=ℝ)]
    simp only [P,same,gv W]
  have eq:c30rTod5ActualAngularNativeDivergenceOperator r.a r.b v z=L z:=by
    apply Finset.sum_congr rfl
    intro k _
    change (fderiv ℝ (fun x=>(∑l:Fin 2,r.a k l x*∂₀ l v x)+r.b k x*v x) z) (knActualAngularAxis k)=_
    rw [(next k z r.contains).fderiv_eq (𝕜:=ℝ)]
    rfl
  have ff:(f∘(chartAt Ω i).symm)=v∘F:=by
    funext t
    have inv(w:E₂):e.symm w=(chartAt Ω i).symm (K w):=by
      change (B.B.chart i).symm w=_
      rw [B.chart i]
      rfl
    change f ((chartAt Ω i).symm t)=f (e.symm (F t))
    rw [inv,c30rTod5_read_write_same_product_angle]
  rw [ff]
  exact (c30rTod5_the_literal_native_weighted_angular_divergence_is_the_original_gaussian_mass_divergence
    (A i).A U r.O.isOpen v r.a r.b (fun k l=>(r.aS k l).contDiffOn) (fun k=>(r.bS k).contDiffOn)
    r.aRead r.bRead (vs.mono r.actual) y r.contains).trans
      (eq.trans (L0 r.contains))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_smooth_angular_density_with_all_native_weak_tests_is_solenoidal_in_every_original_gaussian_room