import integration_tod3.RecoveryActualPuncturedDevelopmentGetsNativeSmoothMarking
import integration_tod3.RecoveryActualDevelopedPotential
import integration_tod3.SpinActualOuterUniformMetricVolume

/-! The global harmonic function used at the finite-pole step is not an
independently supplied harmonic field. It is exp(-u) composed with the
true inverse of the actual development. All derivatives and the
invariant density-divergence equation are taken in the same registered
physical h-atlas. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 SpinClifford PairedGeometry RestHarmonic SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000

variable {B:Type*} [TopologicalSpace B]

theorem actual_recovery_original_smooth_metric_harmonic_gradient_density_really_differentiable
    (A:ActualSpatialMetricAtlas B) (p:B) (u:SpaceModel→ℝ) (x:SpaceModel)
    (hx:x∈(A.chart p).target) (uc:ContDiffAt ℝ 2 u x) (i:Ix3) :
    DifferentiableAt ℝ (fun y=>actualHorizontalChartDensity (A.metric p) y*actualRecoveryGradient (A.metric p) u y i) x := by
  let h := A.metric p
  let O := (A.chart p).target
  have nb : O∈𝓝 x := (A.chart p).open_target.mem_nhds hx
  have sm : ContDiffOn ℝ ∞ (actualHorizontalChartDensity h) O :=
    (actualMatrix_det_contDiffOn O h (A.metricSmooth p)).sqrt (fun y hy=>(A.metricPositive p y hy).ne')
  have inv (j:Ix3) : DifferentiableAt ℝ (fun y=>(h y)⁻¹ i j) x :=
    ((actualMatrix_inverse_coefficient_contDiffOn O h (A.metricSmooth p) (fun y hy=>(A.metricPositive p y hy).ne') i j).contDiffAt nb).differentiableAt (by simp)
  have gr : DifferentiableAt ℝ (fun y=>actualRecoveryGradient h u y i) x := by
    change DifferentiableAt ℝ (fun y=>∑j:Ix3,(h y)⁻¹ i j*normCutSpatialPartial u y j) x
    exact DifferentiableAt.fun_sum fun j _=>(inv j).mul (actual_normCutSpatialPartial_of_C2 u x uc j)
  exact ((sm.contDiffAt nb).differentiableAt (by simp)).mul gr

theorem actual_recovery_same_registered_global_development_carries_reciprocal_to_harmonic
    (A:ActualSpatialMetricAtlas B) (u:B→ℝ) (e:OpenPartialHomeomorph B SpaceModel) (es:e.source=univ)
    (us:∀p,ContDiffOn ℝ ∞ (u ∘ (A.chart p).symm) (A.chart p).target)
    (ys:∀p x,x∈(A.chart p).target→ContDiffAt ℝ ∞ (e ∘ (A.chart p).symm) x)
    (gram:∀p x,x∈(A.chart p).target→
      (actualNativeSpatialJacobian (e ∘ (A.chart p).symm) x).transpose*actualNativeSpatialJacobian (e ∘ (A.chart p).symm) x=
      (Real.exp (u ((A.chart p).symm x)))^2 • A.metric p x)
    (sy:∀p x,x∈(A.chart p).target→∀i j,A.metric p x i j=A.metric p x j i)
    (po:∀p x,x∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)
    (Δ:∀p x,x∈(A.chart p).target→actualRecoveryDensityLaplace (A.metric p) (u ∘ (A.chart p).symm) x=0) :
    let V := fun y=>Real.exp (-u (e.symm y))
    (∀q:B,V (e q)=(Real.exp (u q))⁻¹) ∧ ContDiffOn ℝ ∞ V e.target ∧
      (∀y∈e.target,0<V y) ∧ ∀y∈e.target,actualMPWrittenLaplacian V y=0 := by
  intro V
  have source (p:B) : p∈e.source := es.symm ▸ mem_univ p
  have un (p:B) (z:SpaceModel) (hz:z∈(A.chart p).target) :
      IsUnit (actualNativeSpatialJacobian (e ∘ (A.chart p).symm) z).det := by
    let J := actualNativeSpatialJacobian (e ∘ (A.chart p).symm) z
    let c := (Real.exp (u ((A.chart p).symm z)))^2
    have d : (Jᵀ*J).det=(c • A.metric p z).det := congrArg Matrix.det (gram p z hz)
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_smul,Fintype.card_fin] at d
    have H : 0<c^3*(A.metric p z).det := mul_pos (pow_pos (sq_pos_of_pos (Real.exp_pos _)) _) (A.metricPositive p z hz)
    exact isUnit_iff_ne_zero.mpr (fun h=>by change J.det=0 at h; rw [h,zero_mul] at d; linarith only [d,H])
  have vs (y:SpaceModel) (hy:y∈e.target) : ContDiffAt ℝ ∞ V y := by
    let p := e.symm y
    let w := A.chart p
    let F := (e : B→SpaceModel) ∘ w.symm
    let g := (w : B→SpaceModel) ∘ e.symm
    have pw : p∈w.source := A.memSource p
    have ec := e.symm.continuousAt hy
    have gc : ContinuousAt g y := (w.continuousAt pw).comp ec
    have good : ∀ᶠ z in 𝓝 y,e.symm z∈w.source := ec.eventually (w.open_source.eventually_mem pw)
    have nb : ∀ᶠ z in 𝓝 y,z∈e.target := e.open_target.eventually_mem hy
    have ig : F ∘ g=ᶠ[𝓝 y]id := by
      filter_upwards [nb,good] with z hz h
      change e (w.symm (w (e.symm z)))=z
      rw [w.left_inv h,e.right_inv hz]
    have gx : g y∈w.target := w.map_source pw
    have sm := ys p (g y) gx
    obtain ⟨J,j⟩:=actual_recovery_native_spatial_full_rank_jet_invertible F (g y) sm (un p _ gx)
    have gs := rest_mass_actual_continuous_true_local_inverse_germ F g id y J sm j gc contDiffAt_id ig
    have us' := (us p).contDiffAt (w.open_target.mem_nhds gx)
    have ueq : (fun z=>u (e.symm z))=ᶠ[𝓝 y]((u ∘ w.symm) ∘ g) :=
      good.mono fun z hz=>congrArg u (w.left_inv hz).symm
    exact ((us'.comp y gs).congr_of_eventuallyEq ueq).neg.exp
  refine ⟨fun q=>by change Real.exp (-u (e.symm (e q)))=_; rw [e.left_inv (source q),Real.exp_neg],
    fun y hy=>(vs y hy).contDiffWithinAt,fun _ _=>Real.exp_pos _,?_⟩
  intro y hy
  let p := e.symm y
  let w := A.chart p
  let x := w p
  let F := (e:B→SpaceModel) ∘ w.symm
  let U := u ∘ w.symm
  have pw : p∈w.source := A.memSource p
  have xw : x∈w.target := w.map_source pw
  have yx : F x=y := by change e (w.symm (w (e.symm y)))=y;rw [w.left_inv pw,e.right_inv hy]
  have nb : ∀ᶠ z in 𝓝 x,z∈w.target := w.open_target.eventually_mem xw
  have ft (z:SpaceModel) : F z∈e.target := e.map_source (source _)
  rw [←yx]
  apply actual_recovery_written_potential_harmonic_developed (A.metric p) U V F x
  · filter_upwards [nb] with z hz
    change (Real.exp (u (w.symm z)))^2 • A.metric p z=(actualSpatialJacobian F z).transpose*1*actualSpatialJacobian F z
    rw [Matrix.mul_one];exact (gram p z hz).symm
  · apply Eventually.of_forall
    intro z
    change Real.exp (-u (w.symm z))=Real.exp (-u (e.symm (e (w.symm z))))
    rw [e.left_inv (source _)]
  · exact (ys p x xw).of_le (by simp)
  · exact un p x xw
  · exact nb.mono fun z hz=>⟨(ys p z hz).differentiableAt (by simp),(vs (F z) (ft z)).differentiableAt (by simp),un p z hz⟩
  · exact (vs (F x) (ft x)).of_le (by simp)
  · exact nb.mono fun z hz=>⟨((us p).contDiffAt (w.open_target.mem_nhds hz)).differentiableAt (by simp),sy p z hz,po p z hz⟩
  · exact actual_recovery_original_smooth_metric_harmonic_gradient_density_really_differentiable A p U x xw
      (((us p).contDiffAt (w.open_target.mem_nhds xw)).of_le (by simp))
  · exact Δ p x xw

#print axioms actual_recovery_original_smooth_metric_harmonic_gradient_density_really_differentiable
#print axioms actual_recovery_same_registered_global_development_carries_reciprocal_to_harmonic
end
end EMClassification.Tod3.Recovery