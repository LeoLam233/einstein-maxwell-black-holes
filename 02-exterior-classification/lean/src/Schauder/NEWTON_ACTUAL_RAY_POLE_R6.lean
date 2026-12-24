import TOD4_SCHAUDER_NEWTON_ACTUAL_HESSIAN_R5
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Direct normalization of the physical Newton point source.
Along every genuine unit ray the same compactly supported test
pays exactly its common value at the pole. The Euclidean sphere
mass is 4 pi, fixing the fundamental-solution coefficient. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

def graphNewtonRay (vdir : SpaceModel) (hdir : ‖vdir‖=1) : ℝ →ₗᵢ[ℝ] SpaceModel where
  toLinearMap :=
    { toFun := fun t=>t • vdir
      map_add' := fun a b=>add_smul a b vdir
      map_smul' := fun a b=>mul_smul a b vdir }
  norm_map' := fun t=>by
    change ‖t • vdir‖=‖t‖
    rw [norm_smul,hdir,mul_one]

theorem graphNewtonRay_slope (φ : SpaceModel→ℝ) (hφ : ContDiff ℝ 1 φ)
    (vdir : SpaceModel) (hdir : ‖vdir‖=1) (r : ℝ) :
    deriv (fun t : ℝ=>φ (t • vdir)) r=fderiv ℝ φ (r • vdir) vdir := by
  let L := (graphNewtonRay vdir hdir).toContinuousLinearMap
  have hd : HasFDerivAt (L : ℝ→SpaceModel) L r := L.hasFDerivAt
  have hLine : HasDerivAt (fun t : ℝ=>t • vdir) vdir r := by
    have h := hd.hasDerivAt
    change HasDerivAt (fun t : ℝ=>t • vdir) ((1:ℝ) • vdir) r at h
    simpa only [one_smul] using h
  exact (((hφ.differentiable one_ne_zero (r • vdir)).hasFDerivAt).comp_hasDerivAt r hLine).deriv

theorem actualNewton_unit_ray_test_receipt
    (φ : SpaceModel→ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (vdir : SpaceModel) (hdir : ‖vdir‖=1) :
    (∫ r in Ioi (0:ℝ),fderiv ℝ φ (r • vdir) vdir)= -φ 0 := by
  let L := graphNewtonRay vdir hdir
  have hs : HasCompactSupport (φ ∘ L) := hc.comp_isClosedEmbedding L.isometry.isClosedEmbedding
  have hC : ContDiff ℝ 1 (φ ∘ L) := hφ.comp L.toContinuousLinearMap.contDiff
  have H := HasCompactSupport.integral_Ioi_deriv_eq hC hs (0:ℝ)
  have hEq : (fun t : ℝ=>deriv (φ ∘ L) t)=fun t=>fderiv ℝ φ (t • vdir) vdir :=
    funext (graphNewtonRay_slope φ hφ vdir hdir)
  rw [hEq] at H
  simpa only [Function.comp_apply,map_zero] using H

theorem actualNewton_sphere_area :
    (volume : Measure SpaceModel).toSphere.real univ=4*Real.pi := by
  have hd : Module.finrank ℝ SpaceModel = 3 := finrank_euclideanSpace_fin
  rw [Measure.toSphere_real_apply_univ,hd]
  simp only [Measure.real]
  rw [EuclideanSpace.volume_ball_fin_three (0 : SpaceModel) 1]
  have hπ : 0≤Real.pi*4/3 := by positivity
  simp only [ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal hπ,Nat.cast_ofNat]
  ring

def graphNewtonGradientPair (φ : SpaceModel→ℝ) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,graphNewtonGradient x i * fderiv ℝ φ x (endUnitAxis i)

theorem actualNewton_radial_pair_exact
    (φ : SpaceModel→ℝ) (vdir : SpaceModel) (hdir : ‖vdir‖=1) (r : ℝ) (hr : 0<r) :
    r^2*graphNewtonGradientPair φ (r • vdir)=graphNewtonScale*fderiv ℝ φ (r • vdir) vdir := by
  have hV : (∑ i : Ix3,vdir i • endUnitAxis i)=vdir := by
    apply PiLp.ext
    intro j
    have hu (i : Ix3) : endUnitAxis i j=(if i=j then 1 else 0) := rfl
    simp [hu,mul_ite]
  let P := fderiv ℝ φ (r • vdir)
  have hGrad : (∑ i : Ix3,vdir i*P (endUnitAxis i))=P vdir := by
    conv_rhs => rw [←hV,map_sum]
    simp only [map_smul,smul_eq_mul]
  have hQ : graphNewtonQ (r • vdir)=r^2 := by
    rw [graphNewtonQ_norm,norm_smul,hdir,mul_one,Real.norm_eq_abs,sq_abs]
  have hInner : (r^2)^(-(3/2):ℝ)=r^(-3:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hr.le]
    congr 1
    norm_num
  have hR : r^2*(r^2)^(-(3/2):ℝ)*r=1 := by
    rw [hInner,Real.rpow_neg hr.le]
    field_simp
    norm_num
  unfold graphNewtonGradientPair graphNewtonGradient
  rw [hQ,Finset.mul_sum,←hGrad,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change r^2*(graphNewtonScale*(r^2)^(-(3/2):ℝ)*(r*vdir i)*P (endUnitAxis i)) =
    graphNewtonScale*(vdir i*P (endUnitAxis i))
  linear_combination (graphNewtonScale*vdir i*P (endUnitAxis i))*hR

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.graphNewtonRay_slope
#print axioms EMClassification.Tod4.actualNewton_unit_ray_test_receipt
#print axioms EMClassification.Tod4.actualNewton_sphere_area
#print axioms EMClassification.Tod4.actualNewton_radial_pair_exact