import integration_tod3.RestActualOriginalGraphTimeShear
import integration_tod3.RestActualOriginalGraphLapseEquation
import integration_tod3.RestActualMetricProducedFoliationNormal

/-! The spatial metric and lapse in the original graph are actually
produced by one nonlinear time shear of the same C30R field. In
particular, the outer h and N in the lapse flux are not supplied
with an independent coordinate or asymptotic identification. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

private theorem rest_graph_same_shear_product (θ d : Ix3→ℝ) :
    normRestStationaryShear θ*normRestStationaryShear d=
      normRestStationaryShear (θ+d) := by
  ext i j
  refine Fin.cases ?_ (fun a=>?_) i
  · refine Fin.cases ?_ (fun b=>?_) j
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ]
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,add_comm]
  · refine Fin.cases ?_ (fun b=>?_) j
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ]
    · simp [normRestStationaryShear,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem rest_actual_original_graph_stationary_block_pulls
    (f : ℝ) (γ : Matrix Ix3 Ix3 ℝ) (θ d : Ix3→ℝ) :
    (normRestStationaryShear d).transpose*normRestStationaryCovariant f γ θ*
      normRestStationaryShear d=normRestStationaryCovariant f γ (θ+d) := by
  unfold normRestStationaryCovariant
  rw [←rest_graph_same_shear_product θ d,Matrix.transpose_mul]
  simp only [mul_assoc]

theorem rest_actual_original_graph_stationary_spatial_read
    (f : ℝ) (γ : Matrix Ix3 Ix3 ℝ) (w : Ix3→ℝ) (i j : Ix3) :
    normRestStationaryCovariant f γ w i.succ j.succ=
      f⁻¹*γ i j-f*w i*w j := by
  simp [normRestStationaryCovariant,normRestStationaryShear,normRestStationaryDiagonal,
    Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,Matrix.one_apply]
  ring

theorem rest_actual_original_graph_stationary_inverse00
    (f : ℝ) (γ : Matrix Ix3 Ix3 ℝ) (w : Ix3→ℝ)
    (f0 : f≠0) (U : IsUnit γ.det) :
    (normRestStationaryCovariant f γ w)⁻¹ 0 0=
      -(1-(∑ i : Ix3,∑ j : Ix3,f^2*(γ⁻¹) i j*w i*w j))/f := by
  rw [norm_actual_rest_stationary_inverse_is_true f γ w f0 U]
  let L := normRestStationaryShear (-w)
  let B := normRestStationaryDiagonalInv f γ
  have e0 : (L*B) 0 0= -f⁻¹ := by
    simp [L,B,normRestStationaryShear,normRestStationaryDiagonalInv,
      Matrix.mul_apply,Fin.sum_univ_succ]
  have eS (i : Ix3) : (L*B) 0 i.succ=∑ j : Ix3,(-w j)*(f*(γ⁻¹) j i) := by
    simp [L,B,normRestStationaryShear,normRestStationaryDiagonalInv,
      Matrix.mul_apply,Fin.sum_univ_succ]
  change (L*B*L.transpose) 0 0=_
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply,e0,eS]
  change -f⁻¹*1+(∑ i : Ix3,(∑ j : Ix3,(-w j)*(f*(γ⁻¹) j i))*(-w i))=_
  rw [mul_one]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have E : (∑ j : Ix3,∑ i : Ix3,(-w j)*(f*(γ⁻¹) j i)*(-w i))=
      f*(∑ j : Ix3,∑ i : Ix3,(γ⁻¹) j i*w j*w i) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun i _=>by ring))
  rw [E]
  have Q : (∑ i : Ix3,∑ j : Ix3,f^2*(γ⁻¹) i j*w i*w j)=
      f^2*(∑ i : Ix3,∑ j : Ix3,(γ⁻¹) i j*w i*w j) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  rw [Q]
  field_simp [f0]
  ring

def restActualOriginalAdaptedMetric {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (v : SpaceModel→ℝ) : Cov2 :=
  actualCoordinatePull (restActualGraphTimeShear v) C.metric

theorem rest_actual_original_adapted_metric_reads_one_shift
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (v : SpaceModel→ℝ)
    (t : ℝ) (x : SpaceModel) (hv : DifferentiableAt ℝ v x)
    (S : ∀ s∈Set.uIcc t (t+v x),restTimeWrittenSlice s x∈V) :
    restActualOriginalAdaptedMetric C v (restTimeWrittenSlice t x)=
      normRestStationaryCovariant (restMassSameWrittenF C t x) (restMassSameWrittenGamma C t x)
        (restMassSamePhysicalGraphShift C t v x) := by
  let z := restTimeWrittenSlice t x
  let θ := restActualPhysicalOrbitShift C.metric z
  let d := fun i=>normCutSpatialPartial v x i
  have zz : z∈V := S t left_mem_uIcc
  have j := rest_actual_graph_time_shear_true_Jacobian v z
    ((rest_actual_graph_projection_slice t x).symm ▸ hv)
  change actualChartJacobian (restActualGraphTimeShear v) (restTimeWrittenSlice t x)=_ at j
  rw [rest_actual_graph_projection_slice] at j
  have c := rest_actual_graph_original_metric_constant_along_true_time_fiber C x t (t+v x) S
  have b := rest_actual_orbit_block_is_the_same_physical_metric C.metric z
    (C.timelike z zz).ne (C.symmetric z)
  change C.metric z=normRestStationaryCovariant (-(C.metric z 0 0))
    (restMassSameWrittenGamma C t x) θ at b
  unfold restActualOriginalAdaptedMetric actualCoordinatePull
  rw [j,rest_actual_graph_time_shear_really_translates,c]
  change (normRestStationaryShear d).transpose * C.metric z * normRestStationaryShear d=_
  rw [b,rest_actual_original_graph_stationary_block_pulls,rest_mass_same_written_f_is_Killing_norm]
  congr 1
  funext i
  change θ i+d i=d i+θ i
  exact add_comm _ _

theorem rest_actual_original_adapted_spatial_and_true_lapse
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (v : SpaceModel→ℝ)
    (t : ℝ) (x : SpaceModel) (hv : DifferentiableAt ℝ v x)
    (S : ∀ s∈Set.uIcc t (t+v x),restTimeWrittenSlice s x∈V)
    (H : 0<(restMassPhysicalSpatialBlock (restActualOriginalAdaptedMetric C v)
      (restTimeWrittenSlice t x)).det) :
    let G := restActualOriginalAdaptedMetric C v
    let z := restTimeWrittenSlice t x
    let f := restMassSameWrittenF C t x
    let γ := restMassSameWrittenGamma C t x
    let w := restMassSamePhysicalGraphShift C t v x
    (G z).det<0 ∧
    (∀ i j,restMassPhysicalSpatialBlock G z i j=f⁻¹*γ i j-f*w i*w j) ∧
    restMassTrueGraphLapse G z^2=f/(1-restMassConormalCorrection
      (restMassSameWrittenF C t) (restMassSameWrittenGamma C t) (restMassSamePhysicalGraphShift C t v) x) := by
  let G := restActualOriginalAdaptedMetric C v
  let z := restTimeWrittenSlice t x
  let f := restMassSameWrittenF C t x
  let γ := restMassSameWrittenGamma C t x
  let w := restMassSamePhysicalGraphShift C t v x
  let q := restMassConormalCorrection (restMassSameWrittenF C t) (restMassSameWrittenGamma C t)
    (restMassSamePhysicalGraphShift C t v) x
  have zz : z∈V := S t left_mem_uIcc
  have f0 : 0<f := by
    unfold f
    rw [rest_mass_same_written_f_is_Killing_norm]
    exact neg_pos.mpr (C.timelike z zz)
  have hγ := rest_actual_same_orbit_metric_determinant_positive C.metric z
    (show 0< -(C.metric z 0 0) from neg_pos.mpr (C.timelike z zz))
    (C.negativeDet z zz) (C.symmetric z)
  have γ0 : 0<γ.det := hγ
  have B : G z=normRestStationaryCovariant f γ w :=
    rest_actual_original_adapted_metric_reads_one_shift C v t x hv S
  have L : (G z).det<0 := by
    rw [B]
    unfold normRestStationaryCovariant
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,norm_rest_actual_shear_det,
      norm_rest_actual_stationary_diag_det,one_mul,mul_one]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr f0)
      (mul_pos (pow_pos (inv_pos.mpr f0) _) γ0)
  have P : (G z)⁻¹ 0 0= -(1-q)/f := by
    rw [B]
    exact rest_actual_original_graph_stationary_inverse00 f γ w f0.ne'
      (isUnit_iff_ne_zero.mpr γ0.ne')
  have D : 0 < -((G z)⁻¹ 0 0) :=
    neg_pos.mpr (rest_mass_true_graph_inverse_time_negative G z L H)
  refine ⟨L,fun i j=>?_,?_⟩
  · change G z i.succ j.succ=f⁻¹*γ i j-f*w i*w j
    rw [B]
    exact rest_actual_original_graph_stationary_spatial_read f γ w i j
  · change (Real.sqrt (-((G z)⁻¹ 0 0)))⁻¹^2=f/(1-q)
    rw [inv_pow,Real.sq_sqrt D.le,P,neg_div,neg_neg,inv_div]

#print axioms rest_actual_original_graph_stationary_block_pulls
#print axioms rest_actual_original_graph_stationary_inverse00
#print axioms rest_actual_original_adapted_metric_reads_one_shift
#print axioms rest_actual_original_adapted_spatial_and_true_lapse
end
end EMClassification.Tod3.RestHarmonic
