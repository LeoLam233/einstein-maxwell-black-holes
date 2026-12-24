import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_FIXED_DENSITY_RATIO_R2

/-! The physical normalized graph current is an ordinary tangent
vector on the stationary orbit base. In particular the fixed
density used in the nonlinear mean-zero range is not changing
with the chosen chart or with the graph slope. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix
open scoped BigOperators
noncomputable section

def actualFillingFixedDensityGraphCurrent (G : Cov2) (p : GraphSlopeField)
    (x : SpaceTimeModel) (h : Matrix Ix3 Ix3 ℝ) (i : Ix3) : ℝ :=
  stationaryGraphSpatialFlux G p x i/Real.sqrt h.det

theorem actualFilling_fixed_density_graph_current_same_raise
    (G : Cov2) (p : GraphSlopeField) (x : SpaceTimeModel) (h : Matrix Ix3 Ix3 ℝ)
    (h₀ : 0<h.det) (p₀ : 0<stationaryGraphPressure G p x) (i : Ix3) :
    let a := actualFillingTimeGraphConormal (p x)
    actualFillingFixedDensityGraphCurrent G p x h i=
      (-(chartVolumeDensity G x/Real.sqrt h.det)/Real.sqrt (stationaryGraphPressure G p x))*
        ((G x)⁻¹).mulVec a i.succ := by
  intro a
  unfold actualFillingFixedDensityGraphCurrent
  rw [actualFilling_true_spatial_flux_same_full_conormal_raised]
  have pN := (Real.sqrt_pos.mpr p₀).ne'
  have hN := (Real.sqrt_pos.mpr h₀).ne'
  field_simp [pN,hN]
  rfl

theorem actualFilling_stationary_fixed_density_graph_current_covariance
    (G G' : Cov2) (p p' : GraphSlopeField) (x y : SpaceTimeModel) (J h h' : Matrix Ix3 Ix3 ℝ)
    (j : IsUnit J.det) (gI : IsUnit (G x).det)
    (s : ((G x)⁻¹).transpose=(G x)⁻¹) (s' : ((G' y)⁻¹).transpose=(G' y)⁻¹)
    (h₀ : 0<h.det) (h'₀ : 0<h'.det) (P₀ : 0<stationaryGraphPressure G p x)
    (gR : G' y=(actualFillingStationaryBlock J).transpose*(G x)*actualFillingStationaryBlock J)
    (hR : h'=J.transpose*h*J) (pR : p' y=J.transpose.mulVec (p x)) :
    actualFillingFixedDensityGraphCurrent G' p' y h'=
      (J⁻¹).mulVec (actualFillingFixedDensityGraphCurrent G p x h) := by
  let C := actualFillingStationaryBlock J
  let K := actualFillingStationaryBlock J⁻¹
  let Q := (G x)⁻¹
  let a := actualFillingTimeGraphConormal (p x)
  let a' := actualFillingTimeGraphConormal (p' y)
  have CK : C*K=1 := by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=_
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ j,actualFilling_stationary_block_one]
  have T := actualFilling_stationary_norm_pressure_transport C K Q a CK
  have f : a'=C.transpose.mulVec a := by
    change actualFillingTimeGraphConormal (p' y)=_
    rw [pR]
    exact (actualFilling_stationary_block_conormal_pull_same J (p x)).symm
  have q : (G' y)⁻¹=K*Q*K.transpose := by
    rw [gR]
    exact actualFilling_stationary_written_inverse_pull J (G x) j gI
  have b : stationaryGraphPressure G' p' y=stationaryGraphPressure G p x := by
    calc
      _ = -(a' ⬝ᵥ ((G' y)⁻¹).mulVec a') := actualFilling_true_pressure_same_full_conormal_quadratic G' p' y s'
      _ = -(a ⬝ᵥ Q.mulVec a) := by rw [f,q]; exact T.2
      _ = _ := (actualFilling_true_pressure_same_full_conormal_quadratic G p x s).symm
  have H (i : Ix3) : ((G' y)⁻¹).mulVec a' i.succ=
      (J⁻¹).mulVec (fun j : Ix3=>Q.mulVec a j.succ) i := by
    rw [f,q]
    have T1 : (K*Q*K.transpose).mulVec (C.transpose.mulVec a)=K.mulVec (Q.mulVec a) := T.1
    rw [T1]
    exact actualFilling_stationary_block_same_spatial_raise J⁻¹ _ i
  have det : (G' y).det=J.det^2*(G x).det := by
    rw [gR,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
      actualFilling_stationary_block_determinant]
    ring
  have W : chartVolumeDensity G' y/Real.sqrt h'.det=chartVolumeDensity G x/Real.sqrt h.det := by
    unfold chartVolumeDensity
    rw [det,abs_mul,abs_of_nonneg (sq_nonneg J.det),Real.sqrt_mul (sq_nonneg J.det),
      Real.sqrt_sq_eq_abs,hR,actualFilling_stationary_pull_spatial_density]
    exact mul_div_mul_left _ _ (abs_pos.mpr (isUnit_iff_ne_zero.mp j)).ne'
  let D := -(chartVolumeDensity G x/Real.sqrt h.det)/Real.sqrt (stationaryGraphPressure G p x)
  have DP : 0<stationaryGraphPressure G' p' y := b.symm ▸ P₀
  have R (i : Ix3) : actualFillingFixedDensityGraphCurrent G p x h i=D*Q.mulVec a i.succ :=
    actualFilling_fixed_density_graph_current_same_raise G p x h h₀ P₀ i
  funext i
  rw [actualFilling_fixed_density_graph_current_same_raise G' p' y h' h'₀ DP i,b,W,H i]
  change D*((J⁻¹).mulVec (fun j : Ix3=>Q.mulVec a j.succ) i)=_
  change D*(∑ j : Ix3,(J⁻¹) i j*Q.mulVec a j.succ)=
    ∑ j : Ix3,(J⁻¹) i j*actualFillingFixedDensityGraphCurrent G p x h j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [R j]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_fixed_density_graph_current_same_raise
#print axioms EMClassification.Tod4.actualFilling_stationary_fixed_density_graph_current_covariance
