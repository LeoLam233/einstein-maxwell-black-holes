import TOD6_OTHER_END_ACTUAL_SCALING_AND_REPARAMETRIZING_A_GENUINE_NULL_VELOCITY_CHANGES_ITS_PHYSICAL_NONAFFINITY_BY_THE_EXACT_OBSERVER_CLOCK_DERIVATIVE_R3
import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import RAY_ACTUAL_FLIGHT_PHYSICAL_JET_R2
import C30RSeatEndsActualSmoothSignedGaussianChart

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Exact old-chart acceleration on the original affine geodesic. Both
coordinate derivatives are read from the one physical GeoAt; in particular
this is the nonaffinity of the chosen log clock, not of another Killing line. -/
theorem the_log_of_the_original_shifted_affine_parameter_has_precisely_constant_physical_nonaffinity_in_every_true_spacetime_read
    (H:ClassificationInput (M:=M) (S:=S))(c:ℝ→M×SpaceTimeModel)(p:M)(κ A w t:ℝ):
    let f:=fun s:ℝ=>Real.exp (κ*s-w)-A;let a:=fun r:ℝ=>κ*(r+A)
    let x:=fun u:ℝ=>(phaseIn p (c u)).1;let L:=fun u:ℝ=>(phaseIn p (c u)).2
    let v:=fun s:ℝ=>a (f s) • L (f s);let G:=coordTensor H.g p
    H.GeoAt c (f t)→(c (f t)).1∈(extChartAt STModel p).source→
      HasDerivAt (fun s=>x (f s)) (v t) t ∧
      ∃d:SpaceTimeModel,HasDerivAt v d t ∧ d+chartGamma G (x (f t)) (v t) (v t)=κ • v t:=by
  intro f a x L v G geode src
  have physical:=geode.read p src
  have dx:HasDerivAt x (L (f t)) (f t):=
    (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt _ physical
  have dv:HasDerivAt L ((0:ℝ) • L (f t)-chartGamma G (x (f t)) (L (f t)) (L (f t))) (f t):=by
    have h:HasDerivAt L (geodesicField G (x (f t),L (f t))).2 (f t):=
      (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt _ physical
    simpa only [chartGamma_geodesic,zero_smul,zero_sub] using h
  have dlog:HasDerivAt (fun s:ℝ=>κ*s-w) κ t:=by simpa using ((hasDerivAt_id t).const_mul κ).sub_const w
  have df:HasDerivAt f (a (f t)) t:=by
    have z:=dlog.exp.sub_const A
    convert z using 1 <;> dsimp [f,a] <;> ring
  have da:HasDerivAt a κ (f t):=by simpa [a] using (((hasDerivAt_id (f t)).add_const A).const_mul κ)
  refine ⟨dx.scomp t df,?_⟩
  obtain ⟨d,h,acc⟩:=other_end_actual_native_reparametrized_null_velocity_has_nonaffinity_equal_to_clock_derivative_plus_scaled_old_coefficient
    G x L a f t κ 0 dv da df
  exact ⟨d,h,by simpa only [mul_zero,add_zero] using acc⟩

/-- A native written time row agrees along its straight coordinate line
with the very same physical log-clock ray. Differentiating that equality
on an OPEN interval determines first the time column and then its full
covariant derivative; evaluating the original metric's Koszul identity
on the normalized radial row recovers the entire zero-sheet price. -/
theorem the_original_smooth_Gaussian_room_through_a_true_logarithmically_parameterized_affine_horizon_has_longitudinal_radial_slope_minus_twice_the_same_kappa
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (H:ClassificationInput (M:=M) (S:=S))(c:ℝ→M×SpaceTimeModel)(p:M)(κ A w t:ℝ)
    (j:E→SpaceTimeModel)(z v n:E):
    let f:=fun s:ℝ=>Real.exp (κ*s-w)-A
    let X:=fun u:ℝ=>(phaseIn p (c u)).1
    let G:=coordTensor H.g p;let ray:=fun s:ℝ=>z+s • v
    (∀s,j (ray s)=X (f (t+s)))→
    (∀ᶠ s:ℝ in 𝓝 0,H.GeoAt c (f (t+s)) ∧ (c (f (t+s))).1∈(extChartAt STModel p).source)→
    (∀ᶠ b in 𝓝 z,ContDiffAt ℝ ∞ j b)→
    (∀ᶠ b in 𝓝 z,immersionMetric G j b v n=1)→
      immersionA G j z v=κ • fderiv ℝ j z v ∧ immersionDM G j z n v v= -2*κ:=by
  intro f X G ray axis phys smooth pair
  let L:=fun u:ℝ=>(phaseIn p (c u)).2
  let v₀:=fun s:ℝ=>(κ*(f s+A)) • L (f s)
  let W:=fun s:ℝ=>fderiv ℝ j (ray s) v
  have hr(s:ℝ):HasDerivAt ray v s:=by simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add z
  have rc:Continuous ray:=continuous_iff_continuousAt.mpr (fun s=>(hr s).continuousAt)
  have zero:ray 0=z:=by simp [ray]
  have stable:∀ᶠ s in 𝓝 (0:ℝ),ContDiffAt ℝ ∞ j (ray s):=rc.continuousAt.tendsto.eventually (zero.symm ▸ smooth)
  have shift(s:ℝ):HasDerivAt (fun u:ℝ=>t+u) 1 s:=by simpa using (hasDerivAt_id s).const_add t
  have exactAxis:j∘ray=fun s:ℝ=>X (f (t+s)):=funext axis
  have eq:W=ᶠ[𝓝 (0:ℝ)]fun s:ℝ=>v₀ (t+s):=by
    filter_upwards [phys,stable] with s h reg
    obtain ⟨df,_⟩:=the_log_of_the_original_shifted_affine_parameter_has_precisely_constant_physical_nonaffinity_in_every_true_spacetime_read H c p κ A w (t+s) h.1 h.2
    have l:HasDerivAt (j∘ray) (W s) s:=(reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hr s)
    rw [exactAxis] at l
    have r:HasDerivAt (fun u:ℝ=>X (f (t+u))) (v₀ (t+s)) s:=by simpa only [Function.comp_def,one_smul] using df.scomp s (shift s)
    exact l.unique r
  have p0:H.GeoAt c (f t) ∧ (c (f t)).1∈(extChartAt STModel p).source:=by simpa only [add_zero] using phys.self_of_nhds
  obtain ⟨_,d,dv,acc⟩:=the_log_of_the_original_shifted_affine_parameter_has_precisely_constant_physical_nonaffinity_in_every_true_spacetime_read H c p κ A w t p0.1 p0.2
  have dz:ContDiffAt ℝ (1+1) j z:=smooth.self_of_nhds.of_le (by simp)
  have dJ:DifferentiableAt ℝ (fderiv ℝ j) z:=dz.fderiv_right_succ.differentiableAt (by decide)
  have dW:HasDerivAt W (fderiv ℝ (fderiv ℝ j) z v v) 0:=by
    have h₀:=dJ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hr 0) zero.symm
    simpa using h₀.clm_apply (hasDerivAt_const (0:ℝ) v)
  have dshift:HasDerivAt (fun s:ℝ=>v₀ (t+s)) d 0:=by
    have dd:HasDerivAt v₀ d (t+0):=by simpa only [add_zero] using dv
    simpa only [Function.comp_def,one_smul] using dd.scomp 0 (shift 0)
  have sec:fderiv ℝ (fderiv ℝ j) z v v=d:=dW.unique (dshift.congr_of_eventuallyEq eq)
  have j0:j z=X (f t):=by simpa only [zero,add_zero] using axis 0
  have v0:fderiv ℝ j z v=v₀ t:=by simpa only [W,zero,add_zero] using eq.self_of_nhds
  have acceleration:immersionA G j z v=κ • fderiv ℝ j z v:=by
    change fderiv ℝ (fderiv ℝ j) z v v-(geodesicField G (j z,fderiv ℝ j z v)).2=_
    rw [chartGamma_geodesic,sub_neg_eq_add,sec,j0,v0]
    exact acc
  have unit:∀ᶠ b in 𝓝 z,immersionMetric G j b n v=1:=by
    filter_upwards [pair] with b h
    exact (chartB_symm H.g H.lorentz p (j b) _ _).trans h
  have one:chartB G (j z) (fderiv ℝ j z n) (fderiv ℝ j z v)=1:=unit.self_of_nhds
  have target:j z∈(extChartAt STModel p).target:=j0.symm ▸ (extChartAt STModel p).map_source p0.2
  have zeroD:immersionDM G j z v n v=0:=by
    have eq:(fun b=>immersionMetric G j b n v)=ᶠ[𝓝 z] (fun _=>(1:ℝ)):=unit
    change fderiv ℝ (fun b=>immersionMetric G j b n v) z v=0
    rw [eq.fderiv_eq];simp
  have kos:=immersionA_koszul (actualMetricJetAt H.g H.g_smooth p (j z) target)
    (actualWritten_lorentz_det_negative H.g H.lorentz p target).ne (chartB_symm H.g H.lorentz p (j z)) dz n v
  rw [acceleration,map_smul,smul_eq_mul,one,mul_one,zeroD] at kos
  exact ⟨acceleration,by linarith⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_log_of_the_original_shifted_affine_parameter_has_precisely_constant_physical_nonaffinity_in_every_true_spacetime_read
#print axioms EMClassification.C30RSeatEnds.the_original_smooth_Gaussian_room_through_a_true_logarithmically_parameterized_affine_horizon_has_longitudinal_radial_slope_minus_twice_the_same_kappa
