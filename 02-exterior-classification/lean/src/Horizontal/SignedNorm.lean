import C30RSeatHorizontalCurvatureTrace
import TOD4_HORIZONTAL_GAUSS_CONTORSION_R2
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



open Tod3.PairedGeometry
def c30rAxialTrueTwist (A:Matrix Ix3 Ix3 ℝ):V3:=![A 1 2,A 2 0,A 0 1]

theorem c30rSkewIsItsTrueAxialMatrix (A:Matrix Ix3 Ix3 ℝ) (alt:A.transpose= -A):
    A=horizontalCurvatureMatrix (c30rAxialTrueTwist A) := by
  have a(i j:Ix3):A i j= -A j i:=congrArg (fun m:Matrix Ix3 Ix3 ℝ=>m j i) alt
  have d(i:Ix3):A i i=0:=by linarith only [a i i]
  ext i j;fin_cases i <;> fin_cases j <;> simp [horizontalCurvatureMatrix,c30rAxialTrueTwist,d] <;> apply a

theorem c30rTraceSquareInMetricFrame (h C T:Matrix Ix3 Ix3 ℝ) (U:IsUnit C.det) (g:C.transpose*C=h):
    ((h⁻¹*T)*(h⁻¹*T)).trace=((C⁻¹.transpose*T*C⁻¹)*(C⁻¹.transpose*T*C⁻¹)).trace := by
  have hi:h⁻¹=C⁻¹*C⁻¹.transpose:=by rw [←g,Matrix.mul_inv_rev,Matrix.transpose_nonsing_inv]
  rw [hi]
  let A:=C⁻¹
  change (((A*A.transpose)*T)*((A*A.transpose)*T)).trace=((A.transpose*T*A)*(A.transpose*T*A)).trace
  calc
    _=(A*((A.transpose*T*A)*(A.transpose*T))).trace:=by simp only [Matrix.mul_assoc]
    _=(((A.transpose*T*A)*(A.transpose*T))*A).trace:=Matrix.trace_mul_comm _ _
    _=_:=by simp only [Matrix.mul_assoc]

theorem c30rRegisteredTraceReadsTheActualSignedNorm (h C K Ω:Matrix Ix3 Ix3 ℝ) (N:ℝ)
    (inv:IsUnit C.det) (gram:C.transpose*C=h) (ks:K.transpose=K) (os:Ω.transpose= -Ω):
    let k:=C⁻¹.transpose*K*C⁻¹
    let o:=C⁻¹.transpose*Ω*C⁻¹
    ((h⁻¹*K)*(h⁻¹*K)).trace+(N/2)^2*((h⁻¹*Ω)*(h⁻¹*Ω)).trace=matrixSq k-N^2*sq3 (c30rAxialTrueTwist o)/2 := by
  intro k o
  have sym:k.transpose=k:=by dsimp only [k];simp only [Matrix.transpose_mul,Matrix.transpose_transpose,ks,Matrix.mul_assoc]
  have alt:o.transpose= -o:=by dsimp only [o];simp only [Matrix.transpose_mul,Matrix.transpose_transpose,os,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  rw [c30rTraceSquareInMetricFrame h C K inv gram,c30rTraceSquareInMetricFrame h C Ω inv gram]
  change (k*k).trace+(N/2)^2*(o*o).trace=_
  have k0(i j:Ix3):k i j=k j i:=congrArg (fun m:Matrix Ix3 Ix3 ℝ=>m j i) sym
  have kp:(k*k).trace=matrixSq k:=by
    change (∑i:Ix3,(k*k) i i)=_
    simp only [Matrix.mul_apply,matrixSq,matrixDot]
    apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro j hj;rw [k0 j i]
  let c:=c30rAxialTrueTwist o
  have ot:o=horizontalCurvatureMatrix c:=c30rSkewIsItsTrueAxialMatrix o alt
  have op:(o*o).trace= -2*sq3 c:=by
    let B:Matrix Ix3 Ix3 ℝ:=horizontalCurvatureMatrix c
    have be:(o*o).trace=(B*B).trace:=congrArg (fun m:Matrix Ix3 Ix3 ℝ=>(m*m).trace) ot
    rw [be];change (∑i:Ix3,(B*B) i i)= -2*sq3 c
    conv_lhs => simp only [Matrix.mul_apply]
    simp [B,Fin.sum_univ_succ,horizontalCurvatureMatrix,sq3,dot3];ring
  rw [kp,op];change _=matrixSq k-N^2*sq3 c/2;ring

#print axioms c30rRegisteredTraceReadsTheActualSignedNorm
end
end EMClassification.Tod4



