import TOD2_NORM_TRUE_PLANE_DPHI_NATIVE_WEIGHT_R3
import TOD2_NORM_ACTUAL_NORMALIZED_NATIVE_FARADAY_SKEW_R3
import TOD2_NORM_COLLAR_ALL_NATIVE_WEIGHT_UNIFORM_R2

/-! Choose one cutoff and Maxwell constant before the height.
At every actual plane to which the already verified physical
primitive is restricted, the normalized native slots, actual
transverse and actual horizontal derivatives are paid at the
same ordered radius. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4820
set_option maxHeartbeats 4770000
local notation "E" => SpaceModel
local notation "U" => NormTransverseCylinder
local notation "V" => SpaceTimeModel
local notation "X" => NormPlane
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V M] [ChartedSpace E S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_Maxwell_all_same_graph_decay
    (H:ClassificationInput (M:=M) (S:=S)) (a δ:ℝ) (a0:0<a) (d0:0<δ) (dα:δ≤H.selectedEnd.exponent)
    (Q:E→L[ℝ]E) (qI:Function.Involutive Q) (qN:∀x:E,‖Q x‖=‖x‖) :
    let L := normNullPhaseNativeSpacetimeLinear a Q
    let J := fluxTransferMatrix L
    let g : Cov2 := fun z=>
      let y := (normOriginalTailFrame.symm z).2
      normOriginalStationaryMetricBlock (H.normActualNormalizedNullLapse a Q y)
        (H.normActualNormalizedNullShift a Q y) (H.normActualNormalizedSpatialMetric Q y)
    let F : Cov2 := fun z=>Jᵀ*(show FourMatrix from H.normRealTailWrittenTensor H.F (L z))*J
    let B := writtenFixedHodge g F 1
    ∃R≥max H.R 1,∃C>0,∀(Z A:ℝ),R<Z/2→0≤A→∀(v:X→ℝ) (φ:X→ℂ),
      (∀x,|v x|≤normTransverseRadius Z x/4)→ContDiff ℝ 2 v→
      (∀(x:X) (i:Fin 2),|fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤A)→
      (let P := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
       ∀x u:X,fderiv ℝ φ x u=(chartB F (P x) (eAxis 0) (fderiv ℝ P x u):ℂ)+
          Complex.I*(chartB B (P x) (eAxis 0) (fderiv ℝ P x u):ℂ))→
      ∀x:X,
        let P := normActualNormalizedCollarNativeMark Z v
        let r := normTransverseRadius Z x
        let W := r^(-1-δ/2:ℝ)
        let z := P (0,x)
        (∀i j:Ix4,F z i j= -F z j i ∧ |F z i j|≤C*W ∧ |B z i j|≤C*W) ∧
        (∀i:Fin 2,‖fderiv ℝ φ x (normTruePlanarEndpointAxis i)‖≤(2*(1+A)*C)*W) ∧
        |chartB F z (eAxis 0) (fderiv ℝ P (0,x) normTransverseVerticalDirection)|≤C*W ∧
        |chartB B z (eAxis 0) (fderiv ℝ P (0,x) normTransverseVerticalDirection)|≤C*W := by
  intro L J g F B
  obtain ⟨R,r0,K,k0,rate⟩ := H.norm_actual_normalized_both_native_Maxwell_rates a a0 Q qI qN δ dα
  let C := K*2^(1+δ/2:ℝ)
  refine ⟨R,r0,C,by positivity,?_⟩
  intro Z A far A0 v φ amp vr slope actual x P r W z
  have R1 : 1≤R := (le_max_right H.R 1).trans r0
  have z0 : 0<Z := by linarith only [far,R1]
  have point : (normOriginalTailFrame.symm z).2=normPhysicalUnscaledTransverseCollar Z v (0,x) := by
    unfold z P normActualNormalizedCollarNativeMark
    rw [normOriginalTailFrame.symm_apply_apply]
  obtain ⟨p0,hZ,rhalf,_hcost,wt⟩ := norm_actual_true_plane_native_radius_weights Z δ z0 d0 v amp x
  have Zp : R<‖(normOriginalTailFrame.symm z).2‖ := by
    rw [point]
    exact far.trans_le (((div_le_div_of_nonneg_right hZ (by norm_num : (0:ℝ)≤2))).trans rhalf)
  have bounds (i j:Ix4) : |F z i j|≤C*W ∧ |B z i j|≤C*W := by
    have Q := rate z Zp i j
    rw [point] at Q
    have price : K*‖normPhysicalUnscaledTransverseCollar Z v (0,x)‖^(-1-δ/2:ℝ)≤C*W :=
      (mul_le_mul_of_nonneg_left wt k0.le).trans_eq (by unfold C W;ring)
    exact ⟨Q.1.trans price,Q.2.trans price⟩
  have p := norm_actual_native_planar_Maxwell_derivative_price F B Z z0 v x φ vr.contDiffAt (C*W) A
    (by positivity) A0 (actual x) (bounds 0) (slope x)
  have axis := (norm_actual_native_collar_mark_C2_and_vertical Z v (0,x) vr.contDiffAt).2
  refine ⟨fun i j=>⟨H.norm_actual_normalized_native_Faraday_skew a Q z i j,(bounds i j).1,(bounds i j).2⟩,
    fun i=>(p i).trans_eq (by ring),?_⟩
  rw [axis,chartB_axes,chartB_axes]
  exact bounds 0 3

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_Maxwell_all_same_graph_decay
