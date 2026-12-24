import C30RTod6TheSamePuncturedComparisonLimitRetainsTheUniformAngleOfTheOriginalMovingPhysicalTimeObserverAndItsActualPositivePressureOnEveryBufferedAnnulus
import C30RTod5TheRealPositivePartOfTheOriginalFiniteGraphItselfPaysTheUniformRegularJetAndPressureBeforeOddReflection

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

private theorem tod6_regular_read_of_the_actual_sharp_extension
    (h₀:MetricField M)(X:E→M)(G:Cov2)(μ ν:ℝ)(W:Set E):
    let L:=c30rTod6PhysicalNullRelabel μ ν
    let B:=actualCoordinatePull L G
    (∀z∈W,ContMDiffAt NativeSpaceTimeModel STModel ∞ X (L z)) →
    (∀z∈W,G (L z)=restMassActualNativeSpacetimeTensorPull X h₀ (L z)) →
    EqOn B (restMassActualNativeSpacetimeTensorPull (X ∘ L) h₀) W:=by
  intro L B smooth raw z hz
  have f:DifferentiableAt ℝ (fun w:E=>L w) z:=L.differentiableAt
  have same:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
    X (X ∘ L) h₀ (fun w:E=>L w) z f ((smooth z hz).mdifferentiableAt (by simp))
    (Eventually.of_forall (fun _=>rfl))
  rw [same]
  unfold B actualCoordinatePull
  rw [raw z hz]

private theorem tod6_same_physical_tensor_in_the_two_true_scaled_and_regular_writers
    (h₀:MetricField M)(X:E→M)(B:Cov2)(μ ν κ ε:ℝ)(kp:0<κ)(ep:0<ε)(y:Ω)(z:E):
    let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
    let L:=c30rTod6PhysicalNullRelabel μ ν
    let G:=c30rTod6OriginalPhysicalPositiveZoom X h₀ μ ν κ ε y
    let D:=ε⁻¹ • fderiv ℝ F z
    ContMDiffAt NativeSpaceTimeModel STModel ∞ X (L (F z)) →
    B (F z)=restMassActualNativeSpacetimeTensorPull (X ∘ L) h₀ (F z) →
    ∀a b,chartB G z a b=chartB B (F z) (D a) (D b):=by
  intro F L G D xs write a b
  let f:=fun w:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ w
  let Xr:=X ∘ f
  let Xb:=X ∘ L
  let U:=restMassActualNativeSpacetimeTensorPull Xb h₀
  have cc:=c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room
    μ ν κ ε kp ep y
  have abs(w:E):L (F w)=f w:=cc.2.1 w
  have fs:ContDiff ℝ ∞ f:=contDiff_const.add
    ((both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.const_smul ε)
  have fd:DifferentiableAt ℝ f z:=fs.differentiable (by simp) z
  have FD:DifferentiableAt ℝ F z:=cc.1.differentiable (by simp) z
  have xu:MDifferentiableAt NativeSpaceTimeModel STModel X (f z):=
    (abs z) ▸ xs.mdifferentiableAt (by simp)
  have Lc:ContDiff ℝ ∞ (fun w:E=>L w):=L.contDiff
  have Ls:ContMDiffAt NativeSpaceTimeModel NativeSpaceTimeModel ∞ (fun w:E=>L w) (F z):=
    (contMDiff_iff_contDiff.mpr Lc).contMDiffAt
  have xs₁:MDifferentiableAt NativeSpaceTimeModel STModel X (L (F z)):=
    xs.mdifferentiableAt (by simp)
  have xb:MDifferentiableAt NativeSpaceTimeModel STModel Xb (F z):=
    xs₁.comp (F z) (Ls.mdifferentiableAt (by simp))
  have j:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
    X Xr h₀ f z fd xu (Eventually.of_forall (fun _=>rfl))
  have recut:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut
    Xb Xr h₀ F z FD xb (Eventually.of_forall (fun w=>congrArg X (abs w).symm))
  have A:normalizedRindlerShapeJacobian f z=actualChartJacobian f z:=by
    ext i j
    exact (actual_axis_jacobian f z fd i j).symm
  have raw:G z=ε⁻¹^2 • restMassActualNativeSpacetimeTensorPull Xr h₀ z:=by
    rw [j]
    unfold G c30rTod6OriginalPhysicalPositiveZoom actualCoordinatePull
    rw [←A]
  have scaled(C:Cov2)(p:E)(c:ℝ)(u v:E):chartB (fun w=>c • C w) p u v=c*chartB C p u v:=by
    simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have simple(x w:E):chartB U (F z) x w=chartB B (F z) x w:=by
    simp only [chartB_eval,write,U,Xb]
  calc
    chartB G z a b=chartB (fun w=>ε⁻¹^2 • actualCoordinatePull F U w) z a b:=by
      simp only [chartB_eval,raw,recut,U]
    _=ε⁻¹^2*chartB (actualCoordinatePull F U) z a b:=scaled _ _ _ _ _
    _=ε⁻¹^2*chartB U (F z) (fderiv ℝ F z a) (fderiv ℝ F z b):=
      congrArg (fun v:ℝ=>ε⁻¹^2*v) (rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots F U z FD a b)
    _=chartB B (F z) (D a) (D b):=by
      rw [simple]
      simp only [D,ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul]
      ring

/-- The punctured maximal *parameter limit* inherits a measured angle in its own
shrinking Rindler writer. Transfer across the true two null rulers into its actual
regular graph: both the full gradient and regular normal pressure now follow
from the earlier fillings, for the same sharp tensor at s, not just the old metric. -/
theorem c30rTod6_the_same_punctured_parameter_limit_has_its_actual_positive_regular_gradient_and_pressure_from_the_measured_angles_of_its_own_earlier_fillings
    (Q:ActualNormalizedErnstPotentials H)(s:ℝ)(X:E→M)(Gsigned:Cov2)(h:V→ℝ)(w₀ ρ t:ℝ×Ω→ℝ)
    (oldG:ℕ→Cov2)(oldP:ℕ→GraphSlopeField)(oldz:ℕ→E)(x:V)(μ ν κ ε L m M₀ A b d m₀:ℝ)(y:Ω)(U:Set Ω)
    (m₀p:0<m₀)(kp:0<κ)(ep:0<ε)(mp:0<m)(Ap:0≤A)(bp:0<b)
    (cx:x 0=1)(cy:x 1=0)(cz:x 2=0)(hL:|h x|≤L)
    (hs:DifferentiableAt ℝ h x):
    let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y
    let B:=actualCoordinatePull C Gsigned
    let js:=actualGraphTiltedRepackImmersion h
    let w:=fun a:V=>w₀ (a 0,(a 1,a 2))
    let jr:=actualGraphTiltedRepackImmersion w
    let z:=js x
    let n:=stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z
    let q:=(actualAxisRepack (F z)).2
    let p:=F z
    let r:=fun a:V=>ε*a 0
    let θ:=fun a:V=>(y.1+ε*a 1,y.2+ε*a 2)
    let c:=(2*Real.exp (κ*L)/κ)/Real.sqrt m
    let D:=Real.sqrt (A+c^2)
    (∀ᶠ a in 𝓝 x,
      (r a,θ a)∈Ioo (0:ℝ) d×ˢU ∧
      (r a*Real.cosh (κ*h a),θ a)∈Ioo (0:ℝ) (d/2)×ˢU ∧
      t (r a,θ a)=κ*h a) →
    (∀q∈Ioo (0:ℝ) (d/2)×ˢU,
      w₀ q=ρ q*Real.sinh (t (ρ q,q.2)) ∧
      ∀a∈Ioo (0:ℝ) d,a*Real.cosh (t (a,q.2))=q.1→a=ρ q) →
    DifferentiableAt ℝ w q →
    ContMDiffAt NativeSpaceTimeModel STModel ∞ X (C p) →
    Gsigned (C p)=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s) (C p) →
    IsUnit (G z).det→IsUnit (B p).det→(G z).transpose=G z→(B p).transpose=B p→
    (∃J:E≃L[ℝ]E,∀a a',chartB G z a a'=graphMinkowskiPair (J a) (J a')) →
    (∀i j:Ix4,Tendsto (fun n=>oldG n (oldz n) i j) atTop (𝓝 (G z i j))) →
    (∀i:Ix3,Tendsto (fun n=>(oldP n) (oldz n) i) atTop (𝓝 (actualGraphVerticalPhysicalSlope h z i))) →
    (∀ᶠ n in atTop,m₀≤stationaryGraphPressure (oldG n) (oldP n) (oldz n) ∧
     m≤graphActualClockSquare (oldG n) (axisRead 0) (oldz n) ∧
     -chartB (oldG n) (oldz n) (stationaryGraphNormalCoord (oldG n) (oldP n) (oldz n))
        (graphActualTemporalObserver (oldG n) (axisRead 0) (oldz n))≤M₀) →
    chartB G z (eAxis 0) (eAxis 0)<0→
    b^2≤ -B p 0 0→(∀i:Ix4,|B p i i|≤A)→
    (∀i:Ix3,|(actualGraphFullJetDisplay w q).2.2 i|≤ M₀*(D+c)/b) ∧
    ‖fderiv ℝ w q‖≤3*(M₀*(D+c)/b) ∧
    (2*M₀*c)⁻¹^2≤stationaryGraphPressure B (actualGraphVerticalPhysicalSlope w) p:=by
  intro F C G B js w jr z n q p r θ c D close inverse ws phys raw gD bD gSym bSym fr coeff slopes measured tt vv bb
  obtain ⟨low,gp,_,_,angle⟩:=c30rTod6_the_true_maximal_height_sequence_retains_its_original_angular_boost_and_strict_pressure_on_its_own_punctured_spacetime_limit
    oldG G oldP (actualGraphVerticalPhysicalSlope h) oldz z gD coeff slopes m₀ m M₀ m₀p mp measured
  have gpos:0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) z:=m₀p.trans_le low
  obtain ⟨nn,fut,ort⟩:=c30rTod5_the_exact_written_normal_of_every_actual_positive_graph_pressure_is_unit_future_and_orthogonal_to_the_same_graph
    G h x hs gSym gD gpos
  have same:=c30rTod5_the_same_registered_finite_meridian_and_scaled_roof_agree_throughout_the_actual_regular_regraph_germ
    h w₀ ρ t ε κ d y U x close inverse
  have pos:F z=jr q:=same.self_of_nhds
  have braw:B p=restMassActualNativeSpacetimeTensorPull (X ∘ C) (c30rGlobalSharpTensor Q s) p:=
    (tod6_regular_read_of_the_actual_sharp_extension (c30rGlobalSharpTensor Q s)
      X Gsigned μ ν {p} (fun q hq=>by rwa [show q=p from hq]) (fun q hq=>by rwa [show q=p from hq]))
      (mem_singleton p)
  have pair:=tod6_same_physical_tensor_in_the_two_true_scaled_and_regular_writers (c30rGlobalSharpTensor Q s)
    X B μ ν κ ε kp ep y z phys braw
  have bD':IsUnit (B (jr q)).det:=by rw [←pos];exact bD
  have bS':(B (jr q)).transpose=B (jr q):=by rw [←pos];exact bSym
  have tt':b^2≤ -B (jr q) 0 0:=by rw [←pos];exact vv
  have bounds(i:Ix4):|B (jr q) i i|≤A:=by rw [←pos];exact bb i
  obtain ⟨legs,norm,press⟩:=
    c30rTod5_the_actual_old_finite_central_angle_of_the_same_true_roof_pays_every_regular_first_column_and_positive_pressure
      G B h w x q n κ ε L m M₀ A b y kp ep mp Ap bp cx cy cz hL hs ws pos same pair
      gD bD' gSym bS' fr gp nn tt fut angle ort tt' bounds
  refine ⟨legs,?_,?_⟩
  · change ‖horizonWrittenDualVector (fderiv ℝ w q)‖≤_ at norm
    rw [horizon_written_dual_vector_norm] at norm
    exact norm
  · change (2*M₀*c)⁻¹^2≤stationaryGraphPressure B (actualGraphVerticalPhysicalSlope w) (F z)
    rw [pos]
    exact press


end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_punctured_parameter_limit_has_its_actual_positive_regular_gradient_and_pressure_from_the_measured_angles_of_its_own_earlier_fillings
