import C30RTod5TheSameNormalizedDensityFrameCommutesWithTheOriginalAnisotropicGaussianDilation
import C30RTod5TheDensityCorrectedClockDerivativeReadsTheActualGaussianBasisAndTheSameScaledPhysicalCoframeR3

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap WedgeEdge
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => (ℝ×ℝ)
local notation "N" => C30RTod5GaussianChartModel
local notation "X" => SpaceTimeModel

/-- The actual Dε derivative carries both true input vectors. This is
the full written pullback, including time–angular and radial–angular
entries. -/
theorem c30rTod5_the_original_native_gaussian_dilation_reads_the_actual_full_pulled_bilinear_metric
    (ε:ℝ)(g:Cov2)(z u v:X) :
    chartB (actualCoordinatePull (actualNHDilation ε) g) z u v=
      chartB g (actualNHDilation ε z) (actualNHDilation ε u) (actualNHDilation ε v) := by
  let L:=gncActualFourQuadrantBoostCL ε⁻¹
  let B:ChartBilinear:=(chartB g (actualNHDilation ε z)).bilinearComp L L
  have axes(i:Ix4):L (eAxis i)=actualNHDilationWeights ε i • eAxis i:=by
    fin_cases i <;> simp [L,gncActualFourQuadrantBoostCL,axisRead,eAxis,actualNHDilationWeights]
  have slot(i j:Ix4):actualCoordinatePull (actualNHDilation ε) g z i j=B (eAxis i) (eAxis j):=by
    rw [actualNH_same_native_dilation_covariant_two_slots]
    change _=chartB g (actualNHDilation ε z) (L (eAxis i)) (L (eAxis j))
    rw [axes,axes]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,chartB_axes]
    ring
  calc
    _=B u v:=norm_chartB_eq_bilinear_from_same_axes _ _ _ _ _ slot
    _=_:=by
      change chartB g (actualNHDilation ε z) (L u) (L v)=_
      rw [gnc_actual_four_quadrant_boost_is_same_linear_map,gnc_actual_four_quadrant_boost_is_same_linear_map]
      rfl

/-- Shrinking physical x multiplies the radial leg by ε and the
material-time leg by ε⁻¹, without touching the actual screen.
The angular density derivative in the former is kept. -/
theorem c30rTod5_the_true_original_dilation_of_the_actual_density_coframe_is_its_frame_at_the_small_physical_radius
    (Γ x σ ε:ℝ)(xp:0<x)(ep:0<ε)(D:E→L[ℝ]ℝ)(W:E)(u:N) :
    actualNHDilation ε (c30rTod5ReadActualNativeGaussianPhase
      (c30rTod5ActualDensityClockGaussianFrame Γ x σ D W u)) =
      c30rTod5ReadActualNativeGaussianPhase (c30rTod5ActualDensityClockGaussianFrame Γ (ε*x) σ D W u) := by
  let Q:=c30rTod5WriteActualNativeGaussianPhase
  let P:=c30rTod5ReadActualNativeGaussianPhase
  have sur:Surjective P:=(c30rTod5_the_actual_gaussian_power_clock_shear_has_an_exact_full_native_inverse 0 1 1 (by norm_num) zero_lt_one).2
  have inj:Injective Q:=by
    intro a b h
    obtain ⟨a',rfl⟩:=sur a
    obtain ⟨b',rfl⟩:=sur b
    change c30rTod5WriteActualNativeGaussianPhase (c30rTod5ReadActualNativeGaussianPhase a')=
      c30rTod5WriteActualNativeGaussianPhase (c30rTod5ReadActualNativeGaussianPhase b') at h
    rw [c30rTod5_the_unscaled_actual_four_coordinate_legs_are_one_exact_inverse_to_the_native_phase,
      c30rTod5_the_unscaled_actual_four_coordinate_legs_are_one_exact_inverse_to_the_native_phase] at h
    exact congrArg P h
  have rd(z:X):Q (actualNHDilation ε z)=(ε⁻¹*(Q z).1,ε*(Q z).2.1,(Q z).2.2):=by
    obtain ⟨a,b,c,d⟩:=actualNH_same_native_dilation_axis_reads ε z
    exact Prod.ext a (Prod.ext b (Prod.ext c d))
  apply inj
  change Q (actualNHDilation ε (P (c30rTod5ActualDensityClockGaussianFrame Γ x σ D W u))) =
    c30rTod5WriteActualNativeGaussianPhase
      (c30rTod5ReadActualNativeGaussianPhase (c30rTod5ActualDensityClockGaussianFrame Γ (ε*x) σ D W u))
  rw [rd,c30rTod5_the_unscaled_actual_four_coordinate_legs_are_one_exact_inverse_to_the_native_phase]
  have T:=c30rTod5_the_unscaled_actual_four_coordinate_legs_are_one_exact_inverse_to_the_native_phase
    (c30rTod5ActualDensityClockGaussianFrame Γ (ε*x) σ D W u)
  exact (c30rTod5_the_original_dilation_of_the_same_density_clock_columns_is_exactly_the_frame_at_the_physical_normalized_radius Γ x σ ε xp ep D W u).symm.trans T.symm

theorem c30rTod5_the_actual_rescaled_native_annulus_metric_in_the_density_clock_frame_is_the_true_physical_small_radius_tensor
    {M:Type*}[TopologicalSpace M][ChartedSpace X M]
    (g:MetricField M)(Y:X→M)(ε:ℝ)(ep:0<ε)(z:X)(Γ x σ:ℝ)(xp:0<x)(D:E→L[ℝ]ℝ)(W:E)
    (u v:N) :
    let g₀:=restMassActualNativeSpacetimeTensorPull Y g
    let z' := actualNHDilation ε z
    let J₀:=c30rTod5ReadActualNativeGaussianPhase.comp (c30rTod5ActualDensityClockGaussianFrame Γ x σ D W)
    let J':=(mfderiv STModel STModel Y z').comp
      (c30rTod5ReadActualNativeGaussianPhase.comp (c30rTod5ActualDensityClockGaussianFrame Γ (ε*x) σ D W))
    chartB (actualCoordinatePull (actualNHDilation ε) g₀) z (J₀ u) (J₀ v)=g (Y z') (J' u) (J' v) := by
  intro g₀ z' J₀ J'
  rw [c30rTod5_the_original_native_gaussian_dilation_reads_the_actual_full_pulled_bilinear_metric]
  let P:=c30rTod5ReadActualNativeGaussianPhase.comp (c30rTod5ActualDensityClockGaussianFrame Γ (ε*x) σ D W)
  have read(w:N):actualNHDilation ε (J₀ w)=P w:=
    c30rTod5_the_true_original_dilation_of_the_actual_density_coframe_is_its_frame_at_the_small_physical_radius Γ x σ ε xp ep D W w
  rw [read,read]
  let A:X→L[ℝ]X:=mfderiv STModel STModel Y z'
  let T:ChartBilinear:=(g (Y z')).bilinearComp A A
  change chartB g₀ z' (P u) (P v)=T (P u) (P v)
  exact norm_chartB_eq_bilinear_from_same_axes g₀ z' (P u) (P v) T (fun _ _=>rfl)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_rescaled_native_annulus_metric_in_the_density_clock_frame_is_the_true_physical_small_radius_tensor
