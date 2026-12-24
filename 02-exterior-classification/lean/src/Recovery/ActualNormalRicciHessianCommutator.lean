import integration_tod3.RecoveryActualNormalConformalRicciFromSameFlat

/-! The exact covariant-Hessian commutator at the original
normal chart. The derivative of metric compatibility is read
from the true h, and the curvature term is the same actual
native Ricci, not an independent matrix premise. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17000000

def actualRecoveryGammaAxisJet (h : SpatialCov2) (x : SpaceModel) (d i a b : Ix3) : ℝ :=
  actualNativeSpinPartialMatrix (actualNativeSpinGamma h i) d x a b

theorem actual_native_same_Gamma_axis_jet_lower_symmetric
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a) (x : SpaceModel) (hx : x∈Ω)
    (d i a b : Ix3) :
    actualRecoveryGammaAxisJet h x d i a b=actualRecoveryGammaAxisJet h x d b a i := by
  have A : (fun y=>actualNativeSpinGamma h i y a b)=ᶠ[𝓝 x](fun y=>actualNativeSpinGamma h b y a i) := by
    filter_upwards [O.eventually_mem hx] with y hy
    change normCutIntrinsicGamma h y (endUnitAxis i) (endUnitAxis b) a=
      normCutIntrinsicGamma h y (endUnitAxis b) (endUnitAxis i) a
    rw [norm_original_true_spatial_Christoffel_axes,norm_original_true_spatial_Christoffel_axes]
    apply Finset.sum_congr rfl
    intro k _
    have E : (fun v=>h v i b)=ᶠ[𝓝 y](fun v=>h v b i) :=
      (O.eventually_mem hy).mono fun v hv=>S v hv i b
    rw [show normCutSpatialPartial (fun v=>h v i b) y k=
      normCutSpatialPartial (fun v=>h v b i) y k from
        congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis k)) E.fderiv_eq]
    ring
  exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis d)) A.fderiv_eq

theorem actual_native_normal_DGamma_metric_compatibility
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0)
    (d i a b : Ix3) :
    actualRecoveryHessianAxes (fun y=>h y a b) x d i=
      actualRecoveryGammaAxisJet h x d i a b+actualRecoveryGammaAxisJet h x d i b a := by
  let Γ := actualNativeSpinGamma h i
  let U := fun y=>(Γ y).transpose*h y
  let V := fun y=>h y*Γ y
  have E : actualNativeSpinMetricPartial h i=ᶠ[𝓝 x](fun y=>U y+V y) :=
    (O.eventually_mem hx).mono fun y hy=>actual_native_spin_metric_compatible h i y
      (actual_native_spin_h_det_unit (h y) (S y hy) (P y hy))
      ((O.eventually_mem hy).mono fun v hv=>Matrix.ext (fun a b=>S v hv b a))
  have R := actual_native_spin_PartialMatrix_germ E d
  have G (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>Γ y a b) Ω :=
    actual_native_spin_Gamma_smooth Ω O h H S P i a b
  have Gd (a b : Ix3) : DifferentiableAt ℝ (fun y=>Γ y a b) x :=
    ((G a b).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have Hd (a b : Ix3) : DifferentiableAt ℝ (fun y=>h y a b) x :=
    ((H a b).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have Ud (a b : Ix3) : DifferentiableAt ℝ (fun y=>U y a b) x :=
    ((actual_spatial_matrix_mul_smoothOn (fun y=>(Γ y).transpose) h Ω (fun a b=>G b a) H a b).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have Vd (a b : Ix3) : DifferentiableAt ℝ (fun y=>V y a b) x :=
    ((actual_spatial_matrix_mul_smoothOn h Γ Ω H G a b).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have A : actualNativeSpinPartialMatrix (fun y=>U y+V y) d x=
      actualNativeSpinPartialMatrix U d x+actualNativeSpinPartialMatrix V d x :=
    actual_matrixChartPartial_add U V x d Ud Vd
  rw [A] at R
  have Z : Γ x=0 := actual_native_h_connection_at_normal_jet_zero h x h0 i
  have Q : actualNativeSpinPartialMatrix U d x=(actualNativeSpinPartialMatrix Γ d x).transpose := by
    unfold U
    rw [actual_native_spin_PartialMatrix_mul (fun y=>(Γ y).transpose) h d x (fun a b=>Gd b a) Hd,
      actual_native_spin_PartialMatrix_transpose, h1,Z,Matrix.transpose_zero,mul_one,zero_mul,add_zero]
  have J : actualNativeSpinPartialMatrix V d x=actualNativeSpinPartialMatrix Γ d x := by
    unfold V
    rw [actual_native_spin_PartialMatrix_mul h Γ d x Hd Gd,h1,Z,mul_zero,one_mul,zero_add]
  rw [Q,J,add_comm] at R
  exact congrArg (fun M : SpinRealMatrix=>M a b) R

theorem actual_native_normal_ricci_slot_from_commuted_Gamma_jets
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (h1 : h x=1)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0)
    (j a : Ix3) :
    (∑ i : Ix3,(actualRecoveryGammaAxisJet h x j i a i-
      actualRecoveryGammaAxisJet h x i i a j))=spatialNativeRicci h x a j := by
  simp only [spatialNativeRicci,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  let G := actualRecoveryGammaAxisJet h x
  have W := actual_native_spin_Gamma_Riemann_matrix_read Ω O h x hx H S P i j a i
  change actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x i a=
    actualNativeOriginalRiemannMatrix h i j x i a at W
  have E : actualNativeOriginalRiemannMatrix h i j x i a=G i j i a-G j i i a := by
    rw [←W]
    unfold actualNativeSpinMatrixCurvature
    simp only [actual_native_h_connection_at_normal_jet_zero h x h0,zero_mul,sub_self,add_zero,
      Matrix.sub_apply]
    rfl
  change G j i a i-G i i a j=actualNativeOriginalRiemannMatrix h i j x i a
  have sym : G i i a j=G i j a i :=
    actual_native_same_Gamma_axis_jet_lower_symmetric Ω O h S x hx i i a j
  rw [E,sym]
  have J := actual_native_normal_DGamma_metric_compatibility Ω O h H S P x hx h1 h0 j i a i
  have K := actual_native_normal_DGamma_metric_compatibility Ω O h H S P x hx h1 h0 i j a i
  have M := actual_scalarChartPartial_second_symm (fun y=>h y a i) x
    (((H a i).contDiffAt (O.mem_nhds hx)).of_le (by simp)) j i
  change actualRecoveryHessianAxes (fun y=>h y a i) x j i=
    actualRecoveryHessianAxes (fun y=>h y a i) x i j at M
  exact (show G j i a i-G i j a i=G i j i a-G j i i a by linarith only [J,K,M])

#print axioms actual_native_same_Gamma_axis_jet_lower_symmetric
#print axioms actual_native_normal_DGamma_metric_compatibility
#print axioms actual_native_normal_ricci_slot_from_commuted_Gamma_jets
end
end EMClassification.Tod3.Recovery