import integration_tod3.RecoveryActualNormalConformalRicciPhysical

/-! C30R (conformal-ricci). The same original h that paid the
spin book, its exact electric potential u, the actual Ricci
tensor and the verified flat metric e^{2u}h are assembled.
The local normal-chart expression has no artificial derivatives. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 19500000

theorem actual_native_h_connection_at_normal_jet_zero
    (h : SpatialCov2) (x : SpaceModel)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0) (i : Ix3) :
    actualNativeSpinGamma h i x=0 := by
  ext k j
  change normCutIntrinsicGamma h x (endUnitAxis i) (endUnitAxis j) k=0
  simp only [norm_original_true_spatial_Christoffel_axes,h0,add_zero,sub_zero,
    zero_div,mul_zero,Finset.sum_const_zero]

theorem actual_native_density_Laplace_reads_same_normal_hessian_trace
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (hs : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (us : ContDiffOn ℝ ∞ u Ω)
    (sy : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0) :
    actualRecoveryDensityLaplace h u x=∑ i : Ix3,actualRecoveryHessianAxes u x i i := by
  let ρ := actualHorizontalChartDensity h
  have Hd (i j : Ix3) : DifferentiableAt ℝ (fun y=>h y i j) x :=
    ((hs i j).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have hp : 0<(h x).det := by simp [h1]
  have Dρ (i : Ix3) := actualHorizontal_density_chart_partial h x i hp Hd
  have ρ1 : ρ x=1 := by simp [ρ,actualHorizontalChartDensity,h1]
  have ρ0 (i : Ix3) : normCutSpatialPartial ρ x i=0 := by
    have E : actualHorizontalRaisedMetricDirectional h x i=0 := by
      unfold actualHorizontalRaisedMetricDirectional
      rw [show (fun a b=>normCutSpatialPartial (fun y=>h y a b) x i)=
        (0:SpinRealMatrix) from by ext a b; exact h0 i a b,mul_zero]
    change normCutSpatialPartial (actualHorizontalChartDensity h) x i=0
    rw [(Dρ i).2]
    simp only [E,Matrix.zero_apply,Finset.sum_const_zero,mul_zero]
  unfold actualRecoveryDensityLaplace
  apply Finset.sum_congr rfl
  intro i _
  let V := fun y=>actualRecoveryGradient h u y i
  have vd : DifferentiableAt ℝ V x := by
    change DifferentiableAt ℝ (fun y=>∑ j,((h y)⁻¹) i j*normCutSpatialPartial u y j) x
    exact (HasFDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun j _=>
      (((actual_native_spin_inverse_h_smooth Ω h hs sy po i j).contDiffAt
        (O.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.mul
        (actual_normCutSpatialPartial_of_C2 u x
          ((us.contDiffAt (O.mem_nhds hx)).of_le (by simp)) j).hasFDerivAt)).differentiableAt
  rw [actualHorizontal_axes_same_as_intrinsic i]
  change normCutSpatialPartial (fun y=>ρ y*V y) x i=_
  rw [actual_written_partial_mul ρ V x i (Dρ i).1 vd,ρ0 i,ρ1,zero_mul,zero_add,one_mul]
  exact actual_original_h_raised_gradient_normal_first_jet Ω O h u hs us sy po x hx h1 h0 i i

theorem actual_native_ricci_normal_same_flat_and_Maxwell
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (hs : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (us : ContDiffOn ℝ ∞ u Ω)
    (sy : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (po : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0)
    (flat : ∀ i j,actualNativeOriginalRiemannMatrix (actualRecoveryMetric h u) i j x=0)
    (harmonic : actualRecoveryDensityLaplace h u x=0) (a b : Ix3) :
    let e := actualRecoveryLogDifferentialAxis u x
    spatialNativeRicci h x a b=actualRecoveryHessianAxes u x a b-e a*e b+sq3 e*h x a b := by
  intro e
  let q := actualRecoveryMetric h u
  let Γ := actualNativeSpinGamma h
  let Γq := actualNativeSpinGamma q
  let C := actualRecoveryConformalGammaDifference h u
  let H := actualRecoveryHessianAxes u x
  have Q (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>q y i j) Ω := by
    change ContDiffOn ℝ ∞ (fun y=>(Real.exp (u y))^2*h y i j) Ω
    exact ((Real.contDiff_exp.comp_contDiffOn us).pow 2).mul (hs i j)
  have QS (y : SpaceModel) (hy : y∈Ω) (i j : Ix3) : q y i j=q y j i := by
    change (Real.exp (u y))^2*h y i j=(Real.exp (u y))^2*h y j i
    rw [sy y hy i j]
  have QP (y : SpaceModel) (hy : y∈Ω) : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (q y) v :=
    actual_native_spin_conformal_metric_positive (h y) (Real.exp (u y)) (Real.exp_pos _) (po y hy)
  have eq (i : Ix3) (y : SpaceModel) (hy : y∈Ω) : Γq i y=Γ i y+C i y :=
    actual_conformal_real_Gamma_difference h u y
      ((us.contDiffAt (O.mem_nhds hy)).differentiableAt (by simp))
      (fun a b=>((hs a b).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)) (sy y hy) (po y hy) i
  have zero (i : Ix3) : Γ i x=0 :=
    actual_native_h_connection_at_normal_jet_zero h x h0 i
  have Q0 (i : Ix3) : Γq i x=actualRecoveryConformalNormalDelta e i := by
    rw [eq i x hx,zero,zero_add]
    exact actual_true_conformal_Gamma_difference_at_normal_metric_point h u x h1 i
  have dΓ (d i : Ix3) :
      actualNativeSpinPartialMatrix (Γq i) d x-actualNativeSpinPartialMatrix (Γ i) d x=
        actualRecoveryConformalNormalDelta (H d) i := by
    have ev : (fun y=>Γq i y-Γ i y)=ᶠ[𝓝 x]C i :=
      (O.eventually_mem hx).mono fun y hy=>by
        change Γq i y-Γ i y=C i y
        rw [eq i y hy]
        abel
    have R : actualNativeSpinPartialMatrix (fun y=>Γq i y-Γ i y) d x=
        actualNativeSpinPartialMatrix (C i) d x := by
      ext k j
      have f : (fun y=>(Γq i y-Γ i y) k j)=ᶠ[𝓝 x](fun y=>C i y k j) :=
        ev.mono fun y hy=>congrFun (congrFun hy k) j
      exact congrArg (fun v : SpaceModel→L[ℝ]ℝ=>v (endUnitAxis d)) f.fderiv_eq
    rw [actual_native_spin_PartialMatrix_sub _ _ d x
      (fun k j=>((actual_native_spin_Gamma_smooth Ω O q Q QS QP i k j).contDiffAt
        (O.mem_nhds hx)).differentiableAt (by simp))
      (fun k j=>((actual_native_spin_Gamma_smooth Ω O h hs sy po i k j).contDiffAt
        (O.mem_nhds hx)).differentiableAt (by simp))] at R
    exact R.trans (actual_original_conformal_DGamma_normal_same_hessian Ω O h u hs us sy po x hx h1 h0 d i)
  have RC (i j : Ix3) :
      actualNativeOriginalRiemannMatrix q i j x-actualNativeOriginalRiemannMatrix h i j x=
       actualRecoveryConformalNormalDelta (H i) j-actualRecoveryConformalNormalDelta (H j) i+
       (actualRecoveryConformalNormalDelta e i*actualRecoveryConformalNormalDelta e j-
        actualRecoveryConformalNormalDelta e j*actualRecoveryConformalNormalDelta e i) := by
    have eqR : actualNativeSpinMatrixCurvature Γq i j x=actualNativeOriginalRiemannMatrix q i j x := by
      ext k l
      exact actual_native_spin_Gamma_Riemann_matrix_read Ω O q x hx Q QS QP i j l k
    have ehR : actualNativeSpinMatrixCurvature Γ i j x=actualNativeOriginalRiemannMatrix h i j x := by
      ext k l
      exact actual_native_spin_Gamma_Riemann_matrix_read Ω O h x hx hs sy po i j l k
    rw [←eqR,←ehR]
    unfold actualNativeSpinMatrixCurvature
    rw [Q0,Q0]
    simp only [zero,zero_mul,sub_self,add_zero]
    rw [←dΓ i j,←dΓ j i]
    abel
  have hh (i j : Ix3) : H i j=H j i :=
    actual_scalarChartPartial_second_symm u x ((us.contDiffAt (O.mem_nhds hx)).of_le (by simp)) i j
  have th : ∑ k : Ix3,H k k=0 :=
    (actual_native_density_Laplace_reads_same_normal_hessian_trace Ω O h u hs us sy po x hx h1 h0).symm.trans harmonic
  have E := actual_normal_conformal_Ricci_difference_same_symmetric_hessian e H hh a b
  have BT : (∑ k : Ix3,(actualNativeOriginalRiemannMatrix q k b x-
          actualNativeOriginalRiemannMatrix h k b x) k a)= -spatialNativeRicci h x a b := by
    have fs (k : Ix3) : actualNativeOriginalRiemannMatrix q k b x k a=0 :=
      congrFun (congrFun (flat k b) k) a
    simp only [Matrix.sub_apply,fs,zero_sub,Finset.sum_neg_distrib,spatialNativeRicci,Matrix.of_apply]
  simp_rw [RC] at BT
  have comm : (∑ k : Ix3,(actualRecoveryConformalNormalDelta (H k) b-
      actualRecoveryConformalNormalDelta (H b) k+
      (actualRecoveryConformalNormalDelta e k*actualRecoveryConformalNormalDelta e b-
       actualRecoveryConformalNormalDelta e b*actualRecoveryConformalNormalDelta e k)) k a)=
       (∑ k : Ix3,(actualRecoveryConformalNormalDelta (H k) b-
      actualRecoveryConformalNormalDelta (H b) k+
      actualRecoveryConformalNormalDelta e k*actualRecoveryConformalNormalDelta e b-
      actualRecoveryConformalNormalDelta e b*actualRecoveryConformalNormalDelta e k) k a) := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.add_apply,Matrix.sub_apply]
    abel
  rw [comm,E,th,zero_add] at BT
  rw [h1]
  change spatialNativeRicci h x a b=H a b-e a*e b+sq3 e*(1:SpinRealMatrix) a b
  linarith only [BT]

#print axioms actual_native_h_connection_at_normal_jet_zero
#print axioms actual_native_density_Laplace_reads_same_normal_hessian_trace
#print axioms actual_native_ricci_normal_same_flat_and_Maxwell
end
end EMClassification.Tod3.Recovery