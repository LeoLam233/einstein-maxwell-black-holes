import TOD2_REALIZATION_ACTUAL_NATIVE_OPEN_CARTESIAN_ORIENTATION_R8
import TOD4_ACTUAL_DUAL_CHART_R6

/-! The physical Hodge dual on this same ambient exterior, pulled
from the exact native positive Cartesian frame in all old charts. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology TopologicalSpace Tod4
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]

def originalNativeCartesianAmbientDual (q:M→E) (A B:Cov2) : MetricField M :=
  fun y=>let U:E→L[ℝ]E:=mfderiv STModel STModel q y
    let D:=physicalPointDual (A (q y)) (B (q y)) 1
    ∑i:Ix4,∑j:Ix4,D i j • ((axisRead i).comp U).smulRight ((axisRead j).comp U)

omit [IsManifold STModel ∞ M] in
theorem original_native_cartesian_ambient_dual_pair
    (q:M→E) (A B:Cov2) (y:M) (u v:TVec y) :
    let U:E→L[ℝ]E:=mfderiv STModel STModel q y
    originalNativeCartesianAmbientDual q A B y u v=
      chartB (fun z=>physicalPointDual (A z) (B z) 1) (q y) (U (u:E)) (U (v:E)) := by
  intro U
  have C:=chartB_eval (fun z=>physicalPointDual (A z) (B z) 1) (q y) (U (u:E)) (U (v:E))
  refine Eq.trans ?_ C.symm
  simp only [originalNativeCartesianAmbientDual,sum_apply]
  rfl

theorem original_same_native_cartesian_pullback_recognizes_true_ambient_dual
    (D:Set M) (Do:IsOpen D) (q:M→E) (Q:ContMDiffOn STModel STModel ∞ q D)
    (inv:∀y∈D,Bijective (mfderiv STModel STModel q y))
    (g F:MetricField M) (G: LorentzSignature g) (A B:Cov2)
    (AD:∀y∈D,(A (q y)).det<0)
    (Hg:∀ y∈D,∀u v:TVec y,g y u v=chartB A (q y)
      (mfderiv STModel STModel q y u) (mfderiv STModel STModel q y v))
    (HF:∀ y∈D,∀u v:TVec y,F y u v=chartB B (q y)
      (mfderiv STModel STModel q y u) (mfderiv STModel STModel q y v)) :
    ActualDualOn D g F (originalNativeCartesianAmbientDual q A B) := by
  obtain ⟨o,O⟩:=original_actual_cartesian_developing_chart_produces_one_ambient_orientation D Do q Q inv
  refine ⟨o,?_⟩
  intro p x X Y i j
  let e:=extChartAt STModel p
  let z:=e.symm x
  let U:=mfderiv STModel STModel q z
  let W:=mfderiv STModel STModel e.symm x
  let L:=originalActualNativeWrittenJac q p x
  let J:=fluxTransferMatrix L
  have E₀ : L=U.comp W:=original_actualNativeWrittenJac_exact_manifold_columns D Do q Q p x X Y
  have D₀ : J.det≠0:=by
    have d:=inv z Y
    have w:=actualWrittenInverseDerivative_bijective p x X
    let K : E≃L[ℝ]E:=(LinearEquiv.ofBijective (U.comp W).toLinearMap (d.comp w)).toContinuousLinearEquiv
    have j':L=K.toContinuousLinearMap:=E₀
    let K' := writtenCoordMatrix K.symm.toContinuousLinearMap
    have P : J*K'=1:=by
      unfold J K'
      rw [←actualOrientationJacobian_matrix_eq_flux,j',←writtenCoordMatrix_mul,
        show K.toContinuousLinearMap.comp K.symm.toContinuousLinearMap=ContinuousLinearMap.id ℝ E by
          ext w₀ : 1
          exact K.apply_symm_apply w₀, writtenCoordMatrix_id]
    intro bad
    have x₀:=congrArg Matrix.det P
    rw [Matrix.det_mul,bad,zero_mul,Matrix.det_one] at x₀
    exact zero_ne_one x₀
  have T (v:E) : U (W v)=L v:=(congrArg (fun K:E→L[ℝ]E=>K v) E₀).symm
  have hg : coordTensor g p x=J.transpose*A (q z)*J := by
    ext i j
    rw [fluxTransferMatrix_pair A (q z) L i j]
    change g z (W (eAxis i)) (W (eAxis j))=_
    rw [Hg z Y,T,T]
  have hF : coordTensor F p x=J.transpose*B (q z)*J := by
    ext i j
    rw [fluxTransferMatrix_pair B (q z) L i j]
    change F z (W (eAxis i)) (W (eAxis j))=_
    rw [HF z Y,T,T]
  have Pos : 0<o.sign p x * 1 * J.det:=by
    rw [O,actualOrientationJacobian_matrix_eq_flux,mul_one]
    change 0<(if 0<J.det then (1:ℝ) else -1)*J.det
    rcases lt_or_gt_of_ne D₀ with h|h
    · rw [ite_eq_right h.not_gt,neg_one_mul]
      exact neg_pos.mpr h
    · simpa only [ite_eq_left h,one_mul] using h
  have H:=physicalPointDual_covariant (A (q z)) (coordTensor g p x) (B (q z)) (coordTensor F p x) J
    (o.sign p x) 1 (o.sign_unit p x X Y) (Or.inl rfl) (AD z Y)
    (actualWritten_lorentz_det_negative g G p X) hg hF Pos
  let B₀:Cov2:=fun z=>physicalPointDual (A z) (B z) 1
  change originalNativeCartesianAmbientDual q A B z (W (eAxis i)) (W (eAxis j))=_
  calc
    _=chartB B₀ (q z) (U (W (eAxis i))) (U (W (eAxis j))) :=
      original_native_cartesian_ambient_dual_pair q A B z _ _
    _=chartB B₀ (q z) (L (eAxis i)) (L (eAxis j)) := by rw [T,T]
    _=(J.transpose*B₀ (q z)*J) i j:=(fluxTransferMatrix_pair B₀ (q z) L i j).symm
    _=physicalPointDual (coordTensor g p x) (coordTensor F p x) (o.sign p x) i j:=
      (congrArg (fun A:FourMatrix=>A i j) H).symm
    _=_:=physicalPointDual_eq_coord (coordTensor g p) (coordTensor F p) x (o.sign p x) i j

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_native_cartesian_ambient_dual_pair
#print axioms EMClassification.ConverseGlue.original_same_native_cartesian_pullback_recognizes_true_ambient_dual
