import integration_tod3.StationaryActualRankConnectionGerm
import integration_tod3.StationaryActualGenericChartMetric
import TOD4_EMSTRESS_MATRIX_COVARIANCE_R2

/-! Constant unit conversion (g,F)↦(M²g,MF) uses the same
actual Levi-Civita connection. Both chart derivatives and
the matrix inverse take their true scaling. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def knScaleWrittenTensor (k:ℝ) (G:Cov2) : Cov2 := fun x=>k • G x

theorem kn_scaling_actual_inverse
    (G:FourMatrix) (hG:IsUnit G.det) (k:ℝ) (k0:k≠0) :
    (k • G)⁻¹=k⁻¹ • G⁻¹ := by
  let B := k • G
  let I := k⁻¹ • G⁻¹
  have det : IsUnit B.det := by
    change IsUnit (k • G).det
    rw [Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ k0)).mul hG
  have r : B*I=1 := by
    unfold B I
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,inv_mul_cancel₀ k0,one_smul,
      Matrix.mul_nonsing_inv G hG]
  calc
    B⁻¹=B⁻¹*(B*I) := by rw [r,mul_one]
    _=(B⁻¹*B)*I := by rw [mul_assoc]
    _=I := by rw [Matrix.nonsing_inv_mul B det,one_mul]

theorem kn_scaling_actual_chart_partial
    (f:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (k:ℝ) (i:Ix4)
    (F:DifferentiableAt ℝ f x) :
    chartPartial (fun y=>k*f y) x i=k*chartPartial f x i := by
  have h : HasFDerivAt (fun y=>k*f y) (k • fderiv ℝ f x) x :=
    F.hasFDerivAt.const_smul k
  unfold chartPartial
  rw [h.fderiv]
  rfl

theorem kn_scaling_actual_connection_is_unchanged
    (G:Cov2) (x:SpaceTimeModel) (k:ℝ) (k0:k≠0) (hG:IsUnit (G x).det)
    (reg:∀ i j,DifferentiableAt ℝ (fun y=>G y i j) x) (a i j:Ix4) :
    christoffel (knScaleWrittenTensor k G) x a i j=christoffel G x a i j := by
  unfold christoffel
  have I : (knScaleWrittenTensor k G x)⁻¹=k⁻¹ • (G x)⁻¹ :=
    kn_scaling_actual_inverse (G x) hG k k0
  rw [I]
  have A (i j d:Ix4) : chartPartial (fun y=>knScaleWrittenTensor k G y i j) x d=
      k*chartPartial (fun y=>G y i j) x d := kn_scaling_actual_chart_partial _ x k d (reg i j)
  simp_rw [A]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.smul_apply,smul_eq_mul]
  field_simp [k0]

theorem kn_scaling_actual_Ricci_is_unchanged
    (G:Cov2) (O:Set SpaceTimeModel) (Oo:IsOpen O) (x:SpaceTimeModel) (hx:x∈O)
    (k:ℝ) (k0:k≠0) (hG:∀ y∈O,IsUnit (G y).det)
    (reg:∀ y∈O,∀ i j,DifferentiableAt ℝ (fun z=>G z i j) y) (i j:Ix4) :
    ricci (knScaleWrittenTensor k G) x i j=ricci G x i j := by
  have E (a b c:Ix4) :
      (fun y=>christoffel (knScaleWrittenTensor k G) y a b c)=ᶠ[𝓝 x]
        (fun y=>christoffel G y a b c) :=
    (show ∀ᶠ y in 𝓝 x,y∈O from Oo.mem_nhds hx).mono fun y hy=>
      kn_scaling_actual_connection_is_unchanged G y k k0 (hG y hy) (reg y hy) a b c
  have D (d a b c:Ix4) :
      chartPartial (fun y=>christoffel (knScaleWrittenTensor k G) y a b c) x d=
        chartPartial (fun y=>christoffel G y a b c) x d := by
    unfold chartPartial
    rw [(E a b c).fderiv_eq]
  have R (a b c:Ix4) : christoffel (knScaleWrittenTensor k G) x a b c=
      christoffel G x a b c := (E a b c).eq_of_nhds
  simp only [ricci,D,R]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_scaling_actual_inverse
#print axioms EMClassification.KNConverse.kn_scaling_actual_connection_is_unchanged
#print axioms EMClassification.KNConverse.kn_scaling_actual_Ricci_is_unchanged
