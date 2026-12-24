import TOD2_FORWARD_KN_ACTUAL_THE_SAME_SOURCE_H_ADM_METRIC_GENERATES_A_TRUE_NONLINEAR_NORMAL_CHART_PRESERVING_ITS_HARMONIC_POTENTIAL_FLAT_CONFORMAL_CURVATURE_AND_COVARIANT_HESSIAN_M53
import TOD2_FORWARD_KN_ACTUAL_THE_SAME_TRUE_GAUSS_STATIC_EINSTEIN_TENSOR_AND_SIGNED_ORIGINAL_FIELD_TRANSFER_THROUGH_THE_GENUINE_SPATIAL_NORMAL_CHART_WITH_THE_ORIGINAL_CLOCK_M52
import TOD2_FORWARD_KN_ACTUAL_THE_NEGATIVE_PHYSICAL_ELECTRIC_WEDGE_HAS_EXACTLY_THE_REQUIRED_UNALTERED_STRESS_IN_THE_NONEXTREME_STATIC_HESSIAN_IDENTITY_M51

/-! Static, d>0: the genuine four-dimensional Einstein equation in an
arbitrary marked stationary source chart makes du parallel. The
normal chart, its four-dimensional lift, and its horizontal and temporal
Maxwell rows are produced, not assumptions. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry Tod4 RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_static_nonextreme_Einstein_equation_on_an_actual_open_native_four_dimensional_room_forces_the_electric_Hessian_to_vanish_in_arbitrary_coordinates
    (Ω:Set SpaceModel) (O:IsOpen Ω) (h:SpatialCov2) (p N u:SpaceModel→ℝ)
    (hs:∀a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (ps:ContDiffOn ℝ ∞ p Ω) (ns:ContDiffOn ℝ ∞ N Ω) (us:ContDiffOn ℝ ∞ u Ω)
    (sy:∀y∈Ω,∀i j,h y i j=h y j i) (po:∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (np:∀y∈Ω,0<N y) (x:SpaceModel) (hx:x∈Ω) (d:ℝ) (pd:0<d) (pp:0<p x) (gap:p x^2-N x^2=d^2)
    (flat:∀i j,actualNativeOriginalRiemannMatrix (actualRecoveryMetric h u) i j x=0)
    (harm:∀y∈Ω,actualRecoveryDensityLaplace h u y=0)
    (grad:∀y∈Ω,∀v:SpaceModel,fderiv ℝ p y v=N y*fderiv ℝ u y v ∧ fderiv ℝ N y v=p y*fderiv ℝ u y v)
    (G B:Cov2) (t:ℝ) (W:Set E) (wo:IsOpen W) (clock:restTimeWrittenSlice t x∈W)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun y=>G y i j) W) (ss:∀y,(G y).transpose=G y) (ng:∀y∈W,(G y).det<0)
    (metric:EqOn G (actualRecoveryStaticWritten (fun y=>N y^2) h) W)
    (F:B (restTimeWrittenSlice t x)=actualRecoveryStaticElectricSlots (-(N x)) (actualRecoveryLogDifferentialAxis u x))
    (ein:EinsteinMaxwellAt G B (restTimeWrittenSlice t x)):
    actualRecoveryCovariantHessian h u x=0:=by
  obtain ⟨f,V,fc,f0,vo,zV,into,J,kS,kSym,kPos,k0,kd,fl,ha,back⟩:=
    kn_actual_the_true_source_normal_chart_pays_every_spatial_row_needed_by_static_Einstein_without_a_constant_electric_length Ω O h u hs us sy po x hx flat harm
  let k:=SpatialChartCovariance.actualCoordinatePull f h
  let L:=knActualPhysicalStaticLift f
  let A:=ChartCovariance.actualCoordinatePull L B
  let z:=restTimeWrittenSlice t 0
  have pr:actualRecoveryProductSpace z=0:=by
    apply PiLp.ext;intro i;exact (rest_time_written_slice_reads t 0 i).2
  have addr:L z=restTimeWrittenSlice t x:=by
    change restTimeWrittenSlice (z 0) (f (actualRecoveryProductSpace z))=_
    rw [pr,f0,(rest_time_written_slice_reads t (0:SpaceModel) 0).1]
  have sc:ContDiff ℝ ∞ L:=
    ((axisRead (0:Ix4)).contDiff.smul (contDiff_const (c:=eAxis 0))).add (restSpatialToSpaceTime.contDiff.comp (fc.comp actualRecoveryProductSpace.contDiff))
  let room:=(L⁻¹' W)∩(actualRecoveryProductSpace⁻¹' V)
  have ro:IsOpen room:=(wo.preimage sc.continuous).inter (vo.preimage actualRecoveryProductSpace.continuous)
  have zr:z∈room:=⟨by change L z∈W;rw [addr];exact clock,by change actualRecoveryProductSpace z∈V;rw [pr];exact zV⟩
  have diff (y:SpaceModel) (hy:y∈V):DifferentiableAt ℝ u (f y):=(us.contDiffAt (O.mem_nhds (into hy))).differentiableAt (by simp)
  have df:DifferentiableAt ℝ u (f (actualRecoveryProductSpace z)):=by rw [pr];exact diff 0 zV
  have ew:B (L z)=actualRecoveryStaticElectricSlots (-(N (f (actualRecoveryProductSpace z)))) (actualRecoveryLogDifferentialAxis u (f (actualRecoveryProductSpace z))):=by rwa [addr,pr,f0]
  have em:EinsteinMaxwellAt G B (L z):=addr.symm ▸ ein
  obtain ⟨wind,law⟩:=kn_actual_the_registered_static_spatial_normal_pull_keeps_the_whole_original_Einstein_equation_and_the_actual_negative_two_form W room wo ro G B N u h f fc gs ss ng metric (fun _ hy=>hy.1) (fun y hy=>J _ hy.2) z zr df ew em.1
  have rgrad (y:SpaceModel) (hy:y∈V) (i:Ix3):
      actualRecoveryLogDifferentialAxis (p∘f) y i=N (f y)*actualRecoveryLogDifferentialAxis (u∘f) y i ∧
      actualRecoveryLogDifferentialAxis (N∘f) y i=p (f y)*actualRecoveryLogDifferentialAxis (u∘f) y i:=by
    let v:=fderiv ℝ f y (endUnitAxis i)
    have di:=fc.differentiable (by simp) y
    have chain (a:SpaceModel→ℝ) (da:DifferentiableAt ℝ a (f y)):
        actualRecoveryLogDifferentialAxis (a∘f) y i=fderiv ℝ a (f y) v:=by
      change fderiv ℝ (a∘f) y (endUnitAxis i)=_
      rw [(da.hasFDerivAt.comp y di.hasFDerivAt).fderiv];rfl
    rw [chain p ((ps.contDiffAt (O.mem_nhds (into hy))).differentiableAt (by simp)),chain u (diff y hy),chain N ((ns.contDiffAt (O.mem_nhds (into hy))).differentiableAt (by simp))]
    exact grad _ (into hy) v
  have Z:actualRecoveryCovariantHessian k (u∘f) (actualRecoveryProductSpace z)=0:=by
    apply kn_actual_on_a_true_spatial_normal_chart_the_negative_genuine_electric_wedge_gives_the_same_static_nonextreme_covariant_Hessian_zero V vo k (p∘f) (N∘f) (u∘f) kS (ps.comp fc.contDiffOn into) (ns.comp fc.contDiffOn into) (us.comp fc.contDiffOn into) kSym kPos (fun y hy=>np _ (into hy)) z (pr.symm ▸ zV) (pr.symm ▸ k0) (pr.symm ▸ kd) d pd
    · simpa only [Function.comp_apply,pr,f0] using pp
    · simpa only [Function.comp_apply,pr,f0] using gap
    · simpa only [pr] using fl
    · simpa only [pr] using ha 0 zV
    · rw [pr];exact (vo.eventually_mem zV).mono (fun y hy i=>(rgrad y hy i).2)
    · rw [pr];exact fun i=>(rgrad 0 zV i).1
    · exact wind
    · exact law
  exact back (pr ▸ Z)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_static_nonextreme_Einstein_equation_on_an_actual_open_native_four_dimensional_room_forces_the_electric_Hessian_to_vanish_in_arbitrary_coordinates
