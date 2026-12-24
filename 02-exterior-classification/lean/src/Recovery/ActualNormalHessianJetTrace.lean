import integration_tod3.RecoveryActualLocalHessianHarmonicTrace

/-! Differentiate the original covariant Hessian trace on one
physical chart. At a normal point both inverse metric and
Christoffel first-order terms are the ones computed from h. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 19000000

theorem actual_recovery_partial_three_slot_commutes
    (Ω : Set SpaceModel) (O : IsOpen Ω) (u : SpaceModel→ℝ)
    (U : ContDiffOn ℝ ∞ u Ω) (x : SpaceModel) (hx : x∈Ω) (i j : Ix3) :
    normCutSpatialPartial (fun y=>actualRecoveryHessianAxes u y i j) x i=
      normCutSpatialPartial (fun y=>actualRecoveryHessianAxes u y i i) x j := by
  have H : (fun y=>actualRecoveryHessianAxes u y i j)=ᶠ[𝓝 x](fun y=>actualRecoveryHessianAxes u y j i) :=
    (O.eventually_mem hx).mono fun y hy=>actual_scalarChartPartial_second_symm u y
      ((U.contDiffAt (O.mem_nhds hy)).of_le (by simp)) i j
  let f := fun y=>actualRecoveryLogDifferentialAxis u y i
  have us := actual_normCutSpatialPartial_smoothCoefficients u Ω O U i
  have sym := actual_scalarChartPartial_second_symm f x ((us.contDiffAt (O.mem_nhds hx)).of_le (by simp)) i j
  have E := congrArg (fun D : SpaceModel→L[ℝ]ℝ=>D (endUnitAxis i)) H.fderiv_eq
  exact E.trans sym

theorem actual_native_covariant_hessian_is_smoothOn_same_chart
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>actualRecoveryCovariantHessian h u y i j) Ω := by
  have e (a : Ix3) := actual_normCutSpatialPartial_smoothCoefficients u Ω O U a
  have F := actual_normCutSpatialPartial_smoothCoefficients _ Ω O (e j) i
  have G : ContDiffOn ℝ ∞ (fun y=>∑ a : Ix3,actualNativeSpinGamma h i y a j*
      actualRecoveryLogDifferentialAxis u y a) Ω :=
    ContDiffOn.sum (fun a _=>(actual_native_spin_Gamma_smooth Ω O h H S P i a j).mul (e a))
  exact F.sub G

theorem actual_native_covariant_hessian_normal_derivative_difference
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0)
    (d i j : Ix3) :
    normCutSpatialPartial (fun y=>actualRecoveryCovariantHessian h u y i j) x d=
      normCutSpatialPartial (fun y=>actualRecoveryHessianAxes u y i j) x d-
        ∑ a : Ix3,actualNativeSpinPartialMatrix (actualNativeSpinGamma h i) d x a j*
          actualRecoveryLogDifferentialAxis u x a := by
  let F := fun y=>actualRecoveryHessianAxes u y i j
  let e (a : Ix3) := fun y=>actualRecoveryLogDifferentialAxis u y a
  let g (a : Ix3) := fun y=>actualNativeSpinGamma h i y a j
  let Q (a : Ix3) := fun y=>g a y*e a y
  have es (a : Ix3) := actual_normCutSpatialPartial_smoothCoefficients u Ω O U a
  have Fd : DifferentiableAt ℝ F x :=
    ((actual_normCutSpatialPartial_smoothCoefficients _ Ω O (es j) i).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have Ed (a : Ix3) : DifferentiableAt ℝ (e a) x :=
    ((es a).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have Gd (a : Ix3) : DifferentiableAt ℝ (g a) x :=
    ((actual_native_spin_Gamma_smooth Ω O h H S P i a j).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have qd (a : Ix3) : DifferentiableAt ℝ (Q a) x := (Gd a).mul (Ed a)
  have Sd : DifferentiableAt ℝ (fun y=>∑ a,Q a y) x :=
    (HasFDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun a _=>(qd a).hasFDerivAt)).differentiableAt
  have D := (Fd.hasFDerivAt.sub Sd.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>F y-∑ a,Q a y) x=
    fderiv ℝ F x-fderiv ℝ (fun y=>∑ a,Q a y) x at D
  have E : normCutSpatialPartial (fun y=>F y-∑ a,Q a y) x d=
      normCutSpatialPartial F x d-normCutSpatialPartial (fun y=>∑ a,Q a y) x d :=
    congrArg (fun J : SpaceModel→L[ℝ]ℝ=>J (endUnitAxis d)) D
  change normCutSpatialPartial (fun y=>F y-∑ a,Q a y) x d=_
  rw [E,actual_partial_fun_sum Q x d qd]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change normCutSpatialPartial (fun y=>g a y*e a y) x d=_
  rw [actual_written_partial_mul (g a) (e a) x d (Gd a) (Ed a)]
  have R : g a x=0 := congrFun (congrFun (actual_native_h_connection_at_normal_jet_zero h x h0 i) a) j
  rw [R,zero_mul,add_zero]
  rfl

theorem actual_native_original_harmonic_Hessian_trace_derivative_zero_normal
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0)
    (C : ∀ y∈Ω,actualRecoveryDensityLaplace h u y=0) (d : Ix3) :
    ∑ i : Ix3,normCutSpatialPartial (fun y=>actualRecoveryCovariantHessian h u y i i) x d=0 := by
  let K := fun y=>(h y)⁻¹
  let B := actualRecoveryCovariantHessian h u
  let V (a b : Ix3) := fun y=>K y a b*B y a b
  have c : actualRecoveryHessianTrace h u=ᶠ[𝓝 x](fun _=>0) := by
    filter_upwards [O.eventually_mem hx] with y hy
    have E := actual_harmonic_density_true_covariant_trace_same_open_chart Ω O h u H U S P y hy
    rw [C y hy] at E
    obtain ⟨M,M0⟩ := actual_spin_coframe_gram_positive (h y) (S y hy) (P y hy)
    have D : 0<(h y).det := by rw [←M,Matrix.det_mul,Matrix.det_transpose]; exact mul_pos M0 M0
    exact (mul_eq_zero.mp E.symm).resolve_left (Real.sqrt_pos.2 D).ne'
  have c0 : normCutSpatialPartial (actualRecoveryHessianTrace h u) x d=0 := by
    unfold normCutSpatialPartial
    rw [c.fderiv_eq]
    simp
  have Kd (i j : Ix3) : DifferentiableAt ℝ (fun y=>K y i j) x :=
    ((actual_native_spin_inverse_h_smooth Ω h H S P i j).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have Bd (i j : Ix3) : DifferentiableAt ℝ (fun y=>B y i j) x :=
    ((actual_native_covariant_hessian_is_smoothOn_same_chart Ω O h u H U S P i j).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have vd (i j : Ix3) : DifferentiableAt ℝ (V i j) x := (Kd i j).mul (Bd i j)
  have sd (i : Ix3) : DifferentiableAt ℝ (fun y=>∑ j,V i j y) x :=
    (HasFDerivAt.fun_sum (u:=(Finset.univ : Finset Ix3)) (fun j _=>(vd i j).hasFDerivAt)).differentiableAt
  change normCutSpatialPartial (fun y=>∑ i : Ix3,∑ j : Ix3,V i j y) x d=0 at c0
  rw [actual_partial_fun_sum (fun i y=>∑ j,V i j y) x d sd] at c0
  simp_rw [actual_partial_fun_sum (V _) x d (vd _)] at c0
  have K0 (i j : Ix3) : normCutSpatialPartial (fun y=>K y i j) x d=0 :=
    actual_original_h_inverse_normal_first_jet Ω O h H S P x hx h0 d i j
  have KI : K x=1 := by
    have J : (1:SpinRealMatrix)⁻¹=1 := by
      simpa only [mul_one] using Matrix.nonsing_inv_mul (1:SpinRealMatrix) (by simp)
    change (h x)⁻¹=1
    rw [h1,J]
  have E (i j : Ix3) : normCutSpatialPartial (V i j) x d=
      (1:SpinRealMatrix) i j*normCutSpatialPartial (fun y=>B y i j) x d := by
    change normCutSpatialPartial (fun y=>K y i j*B y i j) x d=_
    rw [actual_written_partial_mul _ _ x d (Kd i j) (Bd i j),K0,KI,zero_mul,zero_add]
  simpa only [E,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using c0

#print axioms actual_recovery_partial_three_slot_commutes
#print axioms actual_native_covariant_hessian_is_smoothOn_same_chart
#print axioms actual_native_covariant_hessian_normal_derivative_difference
#print axioms actual_native_original_harmonic_Hessian_trace_derivative_zero_normal
end
end EMClassification.Tod3.Recovery