import TOD2_NORM_GAUSS_CHAIN_R2
import TOD2_NORM_INTRINSIC_NORMAL_R2

/-! Weingarten in the actual original coordinate tangent basis and
the same unit normal. Its derivative price uses h⁻¹K, requiring
no derivative of an auxiliary orthonormalized spatial basis. -/
namespace EMClassification
open Set Function Filter
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option maxRecDepth 4150
set_option maxHeartbeats 3800000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def normCutShapeOperator (h K : SpatialCov2) (x A : E) : E :=
  WithLp.toLp 2 ((h x)⁻¹ *ᵥ fun i=>endMatrixPair (K x) A (endUnitAxis i))

theorem norm_cut_actual_Weingarten_in_original_frame
    (G : Cov2) (j N : E→F) (h K : SpatialCov2) (x A : E)
    (M : MetricConnectionAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x)
    (hN : DifferentiableAt ℝ N x)
    (eh : ∀i k,h x i k=immersionMetric G j x (endUnitAxis i) (endUnitAxis k))
    (hinv : IsUnit (h x).det)
    (ek : ∀U V,endMatrixPair (K x) U V=
      -chartB G (j x) (N x) (immersionSecond G j x U V))
    (orth : ∀ᶠ y in 𝓝 x,∀V,chartB G (j y) (N y) (fderiv ℝ j y V)=0)
    (unit : ∀ᶠ y in 𝓝 x,chartB G (j y) (N y) (N y)= -1) :
    normCutPullNabla G j N x A=(fderiv ℝ j x) (normCutShapeOperator h K x A) := by
  let g := chartB G (j x)
  let J := fderiv ℝ j x
  let S := normCutShapeOperator h K x A
  let a := normCutPullNabla G j N x A
  let b := J S
  let U := a-b
  have ha (V : E) : g a (J V)=endMatrixPair (K x) A V := by
    rw [ek]
    exact norm_cut_normal_pairing_transport G j N x A V M hj hN (orth.mono (fun _ z=>z V))
  have hb (i : Ix3) : g (J (endUnitAxis i)) b=endMatrixPair (K x) A (endUnitAxis i) := by
    change g (J (endUnitAxis i)) (J S)=_
    rw [←norm_cut_true_metric_all_slots G j h x (endUnitAxis i) S eh,norm_endPair_axis_left]
    change ((h x) *ᵥ ((h x)⁻¹ *ᵥ (fun i=>endMatrixPair (K x) A (endUnitAxis i)))) i = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hinv,Matrix.one_mulVec]
  have hU₁ (i : Ix3) : g (J (endUnitAxis i)) U=0 := by
    change g (J (endUnitAxis i)) (a-b)=0
    rw [map_sub,M.symm (J (endUnitAxis i)) a,ha,hb,sub_self]
  have hU (V : E) : g (J V) U=0 := by
    rw [←sum_smul_endUnitAxis V]
    simp only [map_sum,map_smul,sum_apply,smul_apply,hU₁,smul_zero,Finset.sum_const_zero]
  obtain ⟨s,hs⟩ := norm_cut_normal_line_coordinate G j h x (N x) U eh hinv M.symm
    unit.self_of_nhds orth.self_of_nhds hU
  have hn : g (N x) U=0 := by
    change g (N x) (a-J S)=0
    rw [map_sub,norm_cut_normal_derivative_tangent G j N x A M (hj.differentiableAt (by decide)) hN unit,
      orth.self_of_nhds S,sub_zero]
  have N0 : g (N x) (N x)= -1 := unit.self_of_nhds
  rw [hs,map_smul,N0,smul_eq_mul] at hn
  have zero : s=0 := by linarith only [hn]
  rw [zero,zero_smul] at hs
  exact sub_eq_zero.mp hs

end
end EMClassification
#print axioms EMClassification.norm_cut_actual_Weingarten_in_original_frame
