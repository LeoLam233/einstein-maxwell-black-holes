import TOD2_CORNER_GNC_ACTUAL_FOUR_BOOST_TRUE_LINEAR_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_GAUSSIAN_RADIAL_PARTIALS_R3
import integration_tod3.StationaryActualCoordinateEM

/-! Degenerate near-horizon blow-up in the true four written
coordinates. The transformation is the existing linear normal
boost, not a separate ansatz for the limiting fields. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix WedgeEdge
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHDilation (ε : ℝ) : SpaceTimeModel→SpaceTimeModel :=
  gncActualFourQuadrantBoost ε⁻¹

def actualNHDilationWeights (ε : ℝ) : Ix4→ℝ :=
  ![ε⁻¹,ε,1,1]

theorem actualNH_same_native_dilation_axis_reads (ε : ℝ) (x : SpaceTimeModel) :
    axisRead 0 (actualNHDilation ε x)=ε⁻¹*axisRead 0 x ∧
    axisRead 1 (actualNHDilation ε x)=ε*axisRead 1 x ∧
    axisRead 2 (actualNHDilation ε x)=axisRead 2 x ∧
    axisRead 3 (actualNHDilation ε x)=axisRead 3 x := by
  simpa only [actualNHDilation,div_inv_eq_mul,mul_comm] using
    gnc_actual_four_quadrant_boost_reads_all_coordinates ε⁻¹ x

theorem actualNH_same_native_dilation_jacobian (ε : ℝ) (x : SpaceTimeModel) :
    actualChartJacobian (actualNHDilation ε) x=diagonal (actualNHDilationWeights ε) := by
  obtain ⟨J₀,J₁,J₂,J₃⟩ := gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues ε⁻¹ x
  ext i j
  change actualChartJacobian (gncActualFourQuadrantBoost ε⁻¹) x i j=_
  rw [actual_axis_jacobian _ _ (gnc_actual_four_quadrant_boost_has_true_fderiv ε⁻¹ x).differentiableAt]
  change (fderiv ℝ (gncActualFourQuadrantBoost ε⁻¹) x (eAxis j)) i=_
  fin_cases j
  · change (fderiv ℝ (gncActualFourQuadrantBoost ε⁻¹) x (eAxis 0)) i=diagonal (actualNHDilationWeights ε) i 0
    rw [J₀]
    fin_cases i <;> simp [Matrix.diagonal,actualNHDilationWeights,eAxis]
  · change (fderiv ℝ (gncActualFourQuadrantBoost ε⁻¹) x (eAxis 1)) i=diagonal (actualNHDilationWeights ε) i 1
    rw [J₁]
    fin_cases i <;> simp [Matrix.diagonal,actualNHDilationWeights,eAxis]
  · change (fderiv ℝ (gncActualFourQuadrantBoost ε⁻¹) x (eAxis 2)) i=diagonal (actualNHDilationWeights ε) i 2
    rw [J₂]
    fin_cases i <;> simp [Matrix.diagonal,actualNHDilationWeights,eAxis]
  · change (fderiv ℝ (gncActualFourQuadrantBoost ε⁻¹) x (eAxis 3)) i=diagonal (actualNHDilationWeights ε) i 3
    rw [J₃]
    fin_cases i <;> simp [Matrix.diagonal,actualNHDilationWeights,eAxis]

theorem actualNH_same_native_dilation_orientation (ε : ℝ) (E : ε≠0) (x : SpaceTimeModel) :
    (actualChartJacobian (actualNHDilation ε) x).det=1 := by
  rw [actualNH_same_native_dilation_jacobian,Matrix.det_diagonal,Fin.prod_univ_four]
  simp [actualNHDilationWeights,E]

theorem actualNH_same_native_dilation_covariant_two_slots (ε : ℝ) (g : Cov2)
    (x : SpaceTimeModel) (i j : Ix4) :
    actualCoordinatePull (actualNHDilation ε) g x i j=
      actualNHDilationWeights ε i*g (actualNHDilation ε x) i j*actualNHDilationWeights ε j := by
  let d := actualNHDilationWeights ε
  let A := g (actualNHDilation ε x)
  unfold actualCoordinatePull
  rw [actualNH_same_native_dilation_jacobian]
  change ((diagonal d).transpose*A*diagonal d) i j=_
  have S : (diagonal d).transpose=diagonal d := by
    ext a b
    by_cases h : a=b
    · subst b; rfl
    · simp [Matrix.transpose_apply,Matrix.diagonal,h,Ne.symm h]
  rw [S]
  have left (a b : Ix4) : (diagonal d*A) a b=d a*A a b := by
    rw [Matrix.mul_apply]
    simp [Matrix.diagonal,ite_mul]
  have right (B : Mat) (a b : Ix4) : (B*diagonal d) a b=B a b*d b := by
    rw [Matrix.mul_apply]
    simp [Matrix.diagonal,mul_ite]
  rw [right,left]

theorem actualNH_same_native_dilation_keeps_all_gaussian_metric_coefficients
    (ε : ℝ) (E : ε≠0) (ell h₁ h₂ a b c : SpaceTimeModel→ℝ) :
    actualCoordinatePull (actualNHDilation ε) (actualNHTailMetric ell h₁ h₂ a b c)=
      actualNHTailMetric (ell∘actualNHDilation ε) (h₁∘actualNHDilation ε)
        (h₂∘actualNHDilation ε) (a∘actualNHDilation ε)
        (b∘actualNHDilation ε) (c∘actualNHDilation ε) := by
  ext x i j
  rw [actualNH_same_native_dilation_covariant_two_slots]
  have R := (actualNH_same_native_dilation_axis_reads ε x).2.1
  have K : ε⁻¹*ε=1 := inv_mul_cancel₀ E
  fin_cases i <;> fin_cases j <;>
    simp [actualNHDilationWeights,actualNHTailMetric,gncWrittenMetric,gncMetricMat,R,K,
      mul_inv_cancel₀ E] <;> field_simp [E]

theorem actualNH_same_native_dilation_transports_physical_electrovac
    (ε : ℝ) (E : ε≠0) (g F : Cov2) (V Ω : Set SpaceTimeModel)
    (Vo : IsOpen V) (Ωo : IsOpen Ω) (M : MapsTo (actualNHDilation ε) V Ω)
    (gC : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (FC : ∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) Ω)
    (sym : ∀ y,(g y).transpose=g y) (alt : ∀ y∈Ω,(F y).transpose= -F y)
    (det : ∀ y∈Ω,(g y).det<0) (eq : ∀ y∈Ω,EinsteinMaxwellAt g F y)
    (x : SpaceTimeModel) (X : x∈V) :
    EinsteinMaxwellAt (actualCoordinatePull (actualNHDilation ε) g)
      (actualCoordinatePull (actualNHDilation ε) F) x := by
  have C : ContDiffOn ℝ ∞ (actualNHDilation ε) V := by
    have e : (fun z=>gncActualFourQuadrantBoostCL ε⁻¹ z)=actualNHDilation ε :=
      funext (gnc_actual_four_quadrant_boost_is_same_linear_map ε⁻¹)
    rw [←e]
    exact (gncActualFourQuadrantBoostCL ε⁻¹).contDiff.contDiffOn
  apply actual_EinsteinMaxwell_pull_written_chart g F (actualNHDilation ε) V Ω Vo Ωo C M
    (fun y _=>by rw [actualNH_same_native_dilation_orientation ε E]; exact zero_lt_one)
    gC FC sym alt det eq x X

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_native_dilation_jacobian
#print axioms EMClassification.Tod4.actualNH_same_native_dilation_orientation
#print axioms EMClassification.Tod4.actualNH_same_native_dilation_covariant_two_slots
#print axioms EMClassification.Tod4.actualNH_same_native_dilation_keeps_all_gaussian_metric_coefficients
#print axioms EMClassification.Tod4.actualNH_same_native_dilation_transports_physical_electrovac
