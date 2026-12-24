import integration_tod3.RestActualSpatialGlobalCompactStokes
import integration_tod3.RestActualLapseMassEnergyPointwise
import integration_tod3.PairedFluxActualIntrinsicAtlas
import Mathlib.Tactic.NoncommRing

/-! The original mass energy current is the gradient of one
physical lapse, multiplied by the same lapse. Its vector
coordinate transformation is derived from the actual metric
Gram transformation and the scalar chain rule. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford SwitchedFlux Matrix
open scoped Topology BigOperators Matrix ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_mass_spatial_raising_same_Gram_recharts
    (h h' J : SpinRealMatrix) (h0 : IsUnit h.det) (J0 : IsUnit J.det)
    (H : h'=J.transpose*h*J) (b : Ix3→ℝ) :
    J.mulVec (h'⁻¹.mulVec (J.transpose.mulVec b))=h⁻¹.mulVec b := by
  have jₜ : IsUnit J.transpose.det := by rwa [Matrix.det_transpose]
  have I : h'⁻¹=J⁻¹*h⁻¹*(J.transpose)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [H]
    calc
      _=J⁻¹*(h⁻¹*((J.transpose)⁻¹*J.transpose)*h)*J := by noncomm_ring
      _=1 := by rw [Matrix.nonsing_inv_mul _ jₜ,mul_one,Matrix.nonsing_inv_mul _ h0,
        mul_one,Matrix.nonsing_inv_mul _ J0]
  simp only [Matrix.mulVec_mulVec]
  have P : J*h'⁻¹*J.transpose=h⁻¹ := by
    rw [I]
    calc
      _=(J*J⁻¹)*h⁻¹*((J.transpose)⁻¹*J.transpose) := by noncomm_ring
      _=_ := by rw [Matrix.mul_nonsing_inv _ J0,Matrix.nonsing_inv_mul _ jₜ,one_mul,mul_one]
  have Q : J*(h'⁻¹*J.transpose)=h⁻¹ := by rw [←mul_assoc,P]
  rw [Q]

def restMassActualAtlasLapseCurrent
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (N : M→ℝ) (p : M) (y : SpaceModel) : SpaceModel :=
  WithLp.toLp 2 (restMassNativeLapseCurrent (A.metric p) (N ∘ (A.chart p).symm) y)

theorem rest_mass_actual_atlas_lapse_current_smooth
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (N : M→ℝ) (Ns : restActualSpatialWrittenSmooth A N) (p : M) :
    ContDiffOn ℝ ∞ (restMassActualAtlasLapseCurrent A N p) (A.chart p).target := by
  let U := (A.chart p).target
  let n := N ∘ (A.chart p).symm
  let T := restMassActualAtlasLapseCurrent A N p
  have D := (Ns p).fderiv_of_isOpen (A.chart p).open_target (by simp : ∞+1≤∞)
  have Q (i j : Ix3) := actualMatrix_inverse_coefficient_contDiffOn U (A.metric p)
    (A.metricSmooth p) (fun y hy=>(A.metricPositive p y hy).ne') i j
  have S (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>T y i) U := by
    change ContDiffOn ℝ ∞ (fun y=>n y*restMassNativeGradient (A.metric p) n y i) U
    unfold restMassNativeGradient
    exact (Ns p).mul (ContDiffOn.sum (fun j _=>(Q i j).mul (D.clm_apply contDiffOn_const)))
  change ContDiffOn ℝ ∞ T U
  rw [show T=(fun y=>∑ i : Ix3,T y i • endUnitAxis i) from
    funext (fun y=>(sum_smul_endUnitAxis (T y)).symm)]
  exact ContDiffOn.sum (fun i _=>(S i).smul contDiffOn_const)

theorem rest_mass_actual_atlas_lapse_current_same_physical_vector
    {M : Type*} [TopologicalSpace M] (A : ActualSpatialMetricAtlas M)
    (N : M→ℝ) (Ns : restActualSpatialWrittenSmooth A N)
    (p q x : M) (hx : x∈(A.chart p).source∩(A.chart q).source) :
    fderiv ℝ (A.transition p q) (A.chart p x) (restMassActualAtlasLapseCurrent A N p (A.chart p x))=
      restMassActualAtlasLapseCurrent A N q (A.chart q x) := by
  let y := A.chart p x
  let z := A.chart q x
  let F := A.transition p q
  let J := actualSpatialJacobian F y
  let h := A.metric q z
  let h' := A.metric p y
  let v := N ∘ (A.chart p).symm
  let w := N ∘ (A.chart q).symm
  have Y : y∈(A.chart p).target := (A.chart p).map_source hx.1
  have Z : z∈(A.chart q).target := (A.chart q).map_source hx.2
  have fy : F y=z := A.transition_reads hx.1
  have H : h'=J.transpose*h*J := by
    have T := A.metricTransition p q x hx
    change h'=J.transpose*A.metric q (F y)*J at T
    rwa [fy] at T
  have J0 : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro no
    have T := congrArg Matrix.det H
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,no,zero_mul,zero_mul] at T
    exact (A.metricPositive p y Y).ne' T
  have E : v=ᶠ[𝓝 y] w ∘ F := by
    filter_upwards [actual_spatialAtlas_local_written_overlap A p q x hx] with t ht
    change N ((A.chart p).symm t)=N ((A.chart q).symm ((A.chart q) ((A.chart p).symm t)))
    rw [(A.chart q).left_inv ht.2.2]
  have wD := (((Ns q) z Z).contDiffAt ((A.chart q).open_target.mem_nhds Z)).differentiableAt (by simp)
  have wDF : DifferentiableAt ℝ w (F y) := fy.symm ▸ wD
  have P : normCutSpatialPartial v y=J.transpose.mulVec (normCutSpatialPartial w z) := by
    funext i
    have R := actual_spatial_chart_directional_chain F w y (A.transitionDiff p q x hx) wDF i
    rw [fy] at R
    unfold normCutSpatialPartial
    rw [E.fderiv_eq]
    exact R
  have pN : v y=w z := by
    change N ((A.chart p).symm (A.chart p x))=N ((A.chart q).symm (A.chart q x))
    rw [(A.chart p).left_inv hx.1,(A.chart q).left_inv hx.2]
  let S := restMassActualAtlasLapseCurrent A N p y
  let T := restMassActualAtlasLapseCurrent A N q z
  have Wp : (fun i=>S i)=v y • h'⁻¹.mulVec (normCutSpatialPartial v y) := rfl
  have Wq : (fun i=>T i)=w z • h⁻¹.mulVec (normCutSpatialPartial w z) := rfl
  have D := rest_mass_spatial_raising_same_Gram_recharts h h' J
    (isUnit_iff_ne_zero.mpr (A.metricPositive q z Z).ne') J0 H (normCutSpatialPartial w z)
  have R : J.mulVec (fun i=>S i)=fun i=>T i := by rw [Wp,Wq,Matrix.mulVec_smul,P,D,pN]
  apply PiLp.ext
  intro i
  exact (congrFun (actual_spatial_transfer_vector (fderiv ℝ F y) S) i).symm.trans (congrFun R i)

#print axioms rest_mass_spatial_raising_same_Gram_recharts
#print axioms rest_mass_actual_atlas_lapse_current_smooth
#print axioms rest_mass_actual_atlas_lapse_current_same_physical_vector
end
end EMClassification.Tod3.RestHarmonic
