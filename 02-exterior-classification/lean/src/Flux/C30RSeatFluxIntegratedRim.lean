import _native_ldh_flux_15.C30RSeatFluxOpticalRim
import _native_ldh_flux_15.C30RSeatFluxRimMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The actual angular Gram area of the selected physical spheres, together
with the scalar law, cancels the integrated outgoing discrepancy. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic RestNewton SpinEnd EMClassification.PairedFlux StationaryRicci
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
variable {M Surf:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Surf] [ChartedSpace SpaceModel Surf] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ Surf]

theorem original_weak_graph_has_an_actual_uniform_angular_area_law
    (H:ClassificationInput (M:=M) (S:=Surf)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<O.sameADMMass)
    {V:Type*}{f:Filter V}(y:V→SpaceModel)(g:SpatialCov2)(n:V→ℝ)(X:V→V3)(A:ℝ)(J:V→SpinRealMatrix)
    (far:Tendsto (fun j=>‖y j‖) f atTop) (orth:∀ᶠj in f,(J j).transpose*(J j)=1):
    let μ:=O.sameADMMass
    let C:=O.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H O.twist O.a O.a0 O.m O.A.inverseChart
    let Er:=fun p=>C.ernst ψ (restTimeWrittenSlice τ p)
    let L:=fun z=>Real.sqrt (-C.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (actualWeakErnstU Er z))
    let γ:=fun z=>restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ z)
    (∀ᶠj in f,ActualGraphOnMeasuredOpticalMetric (γ (y j)) (g (y j)) (L (y j)) (n j) (X j) A ‖μ⁻¹ • y j‖) →
      Tendsto (fun j=>‖y j‖^2*restMassNativeSphereTangentGramArea (g (y j)) (J j)) f (𝓝 (μ^2)) := by
  intro μ C ψ Er L γ raw
  let r₀:=max O.cutRadius 0+1
  have rr:O.cutRadius<r₀:=(le_max_left _ _).trans_lt (lt_add_one _)
  have rp:0<r₀:=(le_max_right _ _).trans_lt (lt_add_one _)
  have ratio:Tendsto (fun j=>L (y j)/‖y j‖) f (𝓝 μ⁻¹):=
    (actual_spin_the_original_input_itself_provides_the_reciprocal_ADM_mass_lapse_uniformly_on_its_whole_physical_Cartesian_end_without_rescaling_the_spacetime H τ O mp r₀ rr rp y far).1
  have Lpos:∀ᶠj in f,0<L (y j):=by
    filter_upwards [ratio.eventually_const_lt (show 0<μ⁻¹ from inv_pos.mpr mp),far.eventually_gt_atTop 0] with j price pos
    simpa only [zero_mul] using (lt_div_iff₀ pos).mp price
  let r:=fun j=>‖μ⁻¹ • y j‖
  have sreq(j):r j=‖y j‖/μ:=by
    change ‖μ⁻¹ • y j‖=‖y j‖/μ
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (show 0<μ from mp)),inv_mul_eq_div]
  have sr:Tendsto r f atTop:=by
    apply tendsto_atTop.mpr;intro z
    exact (far.eventually_ge_atTop (z*μ)).mono (fun j pj=>by rw [sreq];exact (le_div_iff₀ mp).mpr pj)
  have rat:Tendsto (fun j=>L (y j)/r j) f (𝓝 1):=by
    have s:=ratio.mul_const μ
    rw [inv_mul_cancel₀ (show μ≠0 from mp.ne')] at s
    exact s.congr (fun j=>by rw [sreq];simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv];ring)
  have opt:=original_critical_ADM_optical_metric_converges_on_every_escaping_filter O.critical O.cutDomain y far
  obtain ⟨conf,weak⟩:=native_weak_graph_on_the_same_optical_metric_has_the_true_induced_metric_limit (fun j=>γ (y j)) (fun j=>g (y j)) r (fun j=>L (y j)) n X A sr rat opt raw
  exact physical_unscaled_ADM_sphere_area_density_has_its_own_positive_mass_limit (fun j=>‖y j‖) (fun j=>L (y j)) (fun j=>g (y j)) J μ mp far ratio conf orth

theorem uniformly_small_measurable_flux_on_finite_angular_measure_has_zero_integral
    {I U:Type*} [MeasurableSpace U] (σ:Measure U) [IsFiniteMeasure σ] {f:Filter I}
    (F:I×U→ℝ) (meas:∀ᶠk in f,AEStronglyMeasurable (fun x=>F (k,x)) σ)
    (lim:Tendsto F (f ×ˢ (⊤:Filter U)) (𝓝 0)):
    (∀ᶠk in f,Integrable (fun x=>F (k,x)) σ) ∧ Tendsto (fun k=>∫x,F (k,x) ∂σ) f (𝓝 0) := by
  have uniform (b:ℝ)(bp:0<b):∀ᶠk in f,∀x,‖F (k,x)‖<b:=by
    obtain ⟨a,ak,c,cx,all⟩:=Filter.eventually_prod_iff.mp (Metric.tendsto_nhds.mp lim b bp)
    have cc:∀x,c x:=by simpa using cx
    exact ak.mono (fun k hk x=>by simpa only [dist_zero_right] using all hk (cc x))
  constructor
  · filter_upwards [meas,uniform 1 zero_lt_one] with k mk h
    exact (integrable_const (μ:=σ) (1:ℝ)).mono' mk (ae_of_all _ (fun x=>(h x).le))
  · apply Metric.tendsto_nhds.mpr
    intro ε ep
    let c:=σ.real univ
    have c0:0≤c:=measureReal_nonneg
    have cp:0<c+1:=by positivity
    set B:=ε/(c+1)
    have bp:0<B:=div_pos ep cp
    filter_upwards [uniform B bp] with k bound
    rw [dist_zero_right]
    calc ‖∫x,F (k,x) ∂σ‖≤B*c:=norm_integral_le_of_norm_le_const (ae_of_all σ (fun x=>(bound x).le))
         _ < B*(c+1):=mul_lt_mul_of_pos_left (lt_add_one _) bp
         _ = ε:=div_mul_cancel₀ _ cp.ne'

#print axioms original_weak_graph_has_an_actual_uniform_angular_area_law
#print axioms uniformly_small_measurable_flux_on_finite_angular_measure_has_zero_integral
end
end EMClassification.Tod3.C30RSeatFlux
