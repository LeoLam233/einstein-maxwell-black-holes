import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ELECTRIC_GRADIENT_HAS_ONE_GLOBAL_UNIT_LENGTH_FROM_ITS_NATIVE_HESSIAN_AND_THE_DISTINGUISHED_END_M31
import TOD2_FORWARD_KN_ACTUAL_SAME_ORIGINAL_IMPROVED_SPIN_AND_PARALLEL_ELECTRIC_GRADIENT_CONSTRUCT_THE_ROUND_DEVELOPING_MAP_AND_ITS_GEOMETRIC_ORIGIN_M30
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_ADM_MARKED_ROUND_SIDE_HAS_ONE_DIMENSIONFUL_DEVELOPED_CENTER_AND_RADIUS_MU_TIMES_P_PLUS_N_ACROSS_ALL_ORIGINAL_ATLAS_CHARTS_M56
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_BOUNDARY_DEVELOPMENT_IN_UNSCALED_CARTESIAN_COORDINATES_CALIBRATES_THE_ELECTRIC_LENGTH_TO_ONE_OVER_THE_ADM_MASS_M56

namespace EMClassification.Tod3.Recovery
open Set Function Filter SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7400000
variable {B:Type*} [TopologicalSpace B]

theorem kn_actual_the_original_connected_atlas_has_exactly_the_boundary_value_of_the_true_electric_energy_in_every_room
    [PreconnectedSpace B] (A:ActualSpatialMetricAtlas B) (u:B→ℝ) (W:ℝ)
    (U:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
    (sy:∀q z,z∈(A.chart q).target→∀i j,A.metric q z i j=A.metric q z j i)
    (po:∀q z,z∈(A.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q z) v)
    (zero:∀q z,z∈(A.chart q).target→actualRecoveryCovariantHessian (A.metric q) (u∘(A.chart q).symm) z=0)
    (escape:ℕ→B)
    (outer:Tendsto (fun n=>actualRecoveryElectricNormSquared (A.metric (escape n))
      (u∘(A.chart (escape n)).symm) (A.chart (escape n) (escape n))) atTop (𝓝 W)):
    ∀q z,z∈(A.chart q).target→
      (∑j:Ix3,normCutSpatialPartial (u∘(A.chart q).symm) z j*
        actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) z j)=W ∧
      ∀i k,actualRecoveryWrittenCovariant (A.metric q) (actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm)) z i k=0 := by
  let p:=knActualGenuineOrbitScalarCovector A u
  let f:=actualRecoveryAtlasAxialScalar A u p
  have cov:=kn_actual_differential_of_one_genuine_orbit_scalar_is_a_covector_in_every_native_chart A u U
  have germ (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target):
      f∘(A.chart q).symm=ᶠ[𝓝 z]actualRecoveryElectricNormSquared (A.metric q) (u∘(A.chart q).symm):=by
    have target:z∈A.halfWrittenTarget univ q:=⟨hz,mem_univ _⟩
    have G:=actual_recovery_registered_axial_scalar_has_true_germ_on_original_half A univ isOpen_univ u p cov
      (fun i y hy=>((U i).contDiffAt ((A.chart i).open_target.mem_nhds hy.1)).differentiableAt (by simp)) q z target
    exact G.mono (fun y hy=>hy.trans (kn_actual_norm_of_the_registered_electric_gradient_is_its_original_intrinsic_energy _ _ y))
  have fd (q:B) (x:SpaceModel) (hx:x∈A.halfWrittenTarget univ q):
      HasFDerivAt (f∘(A.chart q).symm) (0:SpaceModel→L[ℝ]ℝ) x:=by
    let h:=A.metric q
    let v:=u∘(A.chart q).symm
    let Ω:=(A.chart q).target
    have O:= (A.chart q).open_target
    have deriv:DifferentiableAt ℝ (actualRecoveryElectricNormSquared h v) x:=by
      have K (a b:Ix3):DifferentiableAt ℝ (fun y=>(h y)⁻¹ a b) x:=
        ((actual_native_spin_inverse_h_smooth Ω h (A.metricSmooth q) (sy q) (po q) a b).contDiffAt (O.mem_nhds hx.1)).differentiableAt (by simp)
      have D (a:Ix3):DifferentiableAt ℝ (fun y=>actualRecoveryLogDifferentialAxis v y a) x:=
        ((actual_normCutSpatialPartial_smoothCoefficients v Ω O (U q) a).contDiffAt (O.mem_nhds hx.1)).differentiableAt (by simp)
      exact DifferentiableAt.fun_sum (fun a (_:a∈Finset.univ)=>DifferentiableAt.fun_sum (fun b (_:b∈Finset.univ)=>(K a b).mul ((D a).mul (D b))))
    have j (i:Ix3):normCutSpatialPartial (actualRecoveryElectricNormSquared h v) x i=0:=by
      rw [actual_recovery_same_electric_norm_derivative_is_Hessian_contraction Ω O h v (A.metricSmooth q) (U q) (sy q) (po q) x hx.1 i]
      simp [actualRecoveryHessianElectricContraction,show actualRecoveryCovariantHessian h v x=0 from zero q x hx.1]
    have j0:=actual_recovery_linear_map_zero_on_three_axes (fderiv ℝ (actualRecoveryElectricNormSquared h v) x) j
    rw [←j0]
    exact deriv.hasFDerivAt.congr_of_eventuallyEq (germ q x hx.1)
  have cn:=actual_written_zero_derivative_is_one_constant_on_connected_original_side A univ isOpen_univ isPreconnected_univ f fd
  have af (n:ℕ):f (escape n)=actualRecoveryElectricNormSquared (A.metric (escape n))
      (u∘(A.chart (escape n)).symm) (A.chart (escape n) (escape n)):=
    kn_actual_norm_of_the_registered_electric_gradient_is_its_original_intrinsic_energy _ _ _
  intro q z hz
  have localRead: f ((A.chart q).symm z)=actualRecoveryElectricNormSquared (A.metric q) (u∘(A.chart q).symm) z:=(germ q z hz).self_of_nhds
  have eq:(fun n=>actualRecoveryElectricNormSquared (A.metric (escape n)) (u∘(A.chart (escape n)).symm) (A.chart (escape n) (escape n)))=
      fun _ : ℕ=>f ((A.chart q).symm z):=funext (fun n=>(af n).symm.trans (cn _ (mem_univ _) _ (mem_univ _)))
  rw [eq] at outer
  have one:f ((A.chart q).symm z)=W:=tendsto_nhds_unique tendsto_const_nhds outer
  refine ⟨?_,kn_actual_vanishing_same_written_Hessian_makes_the_genuine_electric_gradient_parallel (A.chart q).target (A.chart q).open_target (A.metric q) _ (A.metricSmooth q) (U q) (sy q) (po q) z hz (zero q z hz)⟩
  have v:=(kn_actual_norm_of_the_registered_electric_gradient_is_its_original_intrinsic_energy _ _ _).trans (localRead.symm.trans one)
  simp only [Fin.sum_univ_three]
  exact v


theorem kn_actual_the_local_improved_spin_limits_and_true_source_Hessian_build_a_single_developed_map_with_the_original_ADM_mass_and_unscaled_lapse_radius
    {B:Type*} [TopologicalSpace B] [LocallyPathConnectedSpace B] [SimplyConnectedSpace B]
    (A:ActualSpatialMetricAtlas B) (u:B→ℝ) (b:B) (μ:ℝ) (mp:0<μ)
    (us:∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
    (tr:∀i j x,x∈(A.chart i).source∩(A.chart j).source→ContDiffAt ℝ ∞ (A.transition i j) (A.chart i x))
    (sy:∀q z,z∈(A.chart q).target→∀i j,A.metric q z i j=A.metric q z j i)
    (hp:∀q z,z∈(A.chart q).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric q z) w)
    (improved:∀x,Nonempty (ActualLocalImprovedLimitAtPoint A u x))
    (zero:∀q z,z∈(A.chart q).target→actualRecoveryCovariantHessian (A.metric q) (u∘(A.chart q).symm) z=0)
    (escape:ℕ→B) (J:ℕ→SpinRealMatrix) (det:∀n,IsUnit (J n).det)
    (g:∀i j:Ix3,Tendsto (fun n=>((J n).transpose*A.metric (escape n) (A.chart (escape n) (escape n))*J n) i j) atTop (𝓝 ((μ^2 • (1:SpinRealMatrix)) i j)))
    (e:∀i:Ix3,Tendsto (fun n=>(J n).transpose.mulVec (actualRecoveryLogDifferentialAxis (u∘(A.chart (escape n)).symm) (A.chart (escape n) (escape n))) i) atTop (𝓝 ((Pi.single (0:Ix3) (1:ℝ):Tangent) i))):
    ∃(Y:B→SpaceModel) (c:SpaceModel),IsLocalHomeomorph Y ∧
      (∀q z,z∈(A.chart q).target→ContDiffAt ℝ ∞ (Y∘(A.chart q).symm) z ∧
        (actualNativeSpatialJacobian (Y∘(A.chart q).symm) z).transpose*actualNativeSpatialJacobian (Y∘(A.chart q).symm) z=
          (Real.exp (u ((A.chart q).symm z)))^2 • A.metric q z) ∧
      (∀x,dist (Y x) c=μ*Real.exp (u x)) ∧
      ∀(d:ℝ) (p N:B→ℝ),(∀x,0<p x+N x)→(∀x,u x=Real.log (p x+N x))→
        ∀x,dist ((actualRoundLapseScale d)⁻¹ • Y x) ((actualRoundLapseScale d)⁻¹ • c)=μ*actualRoundLapseRadius d (p x) (N x) := by
  have limit:=kn_actual_original_unscaled_end_chart_calibrates_the_electric_length_to_inverse_mass_without_changing_the_original_input A u escape μ mp J det g e
  have price:=kn_actual_the_original_connected_atlas_has_exactly_the_boundary_value_of_the_true_electric_energy_in_every_room A u (μ⁻¹^2) us sy hp zero escape limit
  obtain ⟨Y,yl,dev⟩:=actual_recovery_one_original_development_from_local_improved_limits A u us tr sy hp improved b
  let l:=fun x=>Real.exp (u x)
  have du (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target):DifferentiableAt ℝ (u∘(A.chart q).symm) z:=
    ((us q).contDiffAt ((A.chart q).open_target.mem_nhds hz)).differentiableAt (by simp)
  have logE (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target):
      nativeSpinConformalLogDifferential (l∘(A.chart q).symm) z=fun j=>normCutSpatialPartial (u∘(A.chart q).symm) z j:=
    actual_native_exp_log_differential _ _ (du q z hz)
  have w (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target):
      actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm) z=actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) z:=by
    unfold actualRecoveryLogVector
    rw [logE q z hz]
    rfl
  have wd (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target) (i k:Ix3):
      actualRecoveryWrittenCovariant (A.metric q) (actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm)) z i k=0:=by
    have eq:(fun y=>actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm) y k)=ᶠ[𝓝 z]
        (fun y=>actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) y k):=
      ((A.chart q).open_target.eventually_mem hz).mono (fun y hy=>congrFun (w q y hy) k)
    have h:=(price q z hz).2 i k
    unfold actualRecoveryWrittenCovariant normCutSpatialPartial at h ⊢
    rw [eq.fderiv_eq,w q z hz]
    exact h
  obtain ⟨c,_,rad⟩:=kn_actual_the_one_dimensional_ADM_mass_in_the_unscaled_original_Atlas_fixes_the_same_global_developing_center_and_the_radius_mu_times_l A l Y b μ mp
    (fun x=>Real.exp_pos (u x)) (fun q=>(us q).exp.of_le (by norm_num))
    (fun q z hz=>((dev q z hz).1.of_le (by norm_num)).contDiffWithinAt) sy hp
    (fun q z hz=>by rw [logE q z hz,w q z hz];exact (price q z hz).1) wd (fun q z hz=>(dev q z hz).2)
  refine ⟨Y,c,yl,dev,rad,?_⟩
  intro d p N pn same x
  let k:=actualRoundLapseScale d
  have kp:0<k:=actual_round_lapse_scale_positive d
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr kp).le,←dist_eq_norm,rad x]
  change k⁻¹*(μ*Real.exp (u x))=μ*((p x+N x)/k)
  rw [same x,Real.exp_log (pn x),div_eq_mul_inv]
  ring


end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_local_improved_spin_limits_and_true_source_Hessian_build_a_single_developed_map_with_the_original_ADM_mass_and_unscaled_lapse_radius
