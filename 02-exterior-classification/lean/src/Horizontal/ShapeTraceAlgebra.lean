import C30RSeatHorizontalShiftCurrent
import TOD4_HORIZONTAL_ACTUAL_INTRINSIC_DENSITY_DIVERGENCE_R4
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


def c30rRawSpatialShiftGradient (h:SpatialCov2) (X:SpaceModel→Ix3→ℝ) (b:SpaceModel):Matrix Ix3 Ix3 ℝ:=
  Matrix.of (fun i j=>normCutSpatialPartial (fun y=>X y i) b j+
    ∑ k,normCutIntrinsicGamma h b (endUnitAxis j) (endUnitAxis k) i*X b k)

/-- The endomorphism X tensor (Omega X) before it is lowered by h:
the correction changes K but has zero trace. -/
def c30rVerticalBracketCorrection (X:Ix3→ℝ) (Ω:Matrix Ix3 Ix3 ℝ):Matrix Ix3 Ix3 ℝ:=
  Matrix.of (fun i j=>X i*∑k,Ω j k*X k)

theorem c30rActualCurvatureTraceFeeVanishes (X:Ix3→ℝ) (Ω:Matrix Ix3 Ix3 ℝ) (sk:∀i j,Ω i j= -Ω j i):
    Matrix.trace (c30rVerticalBracketCorrection X Ω)=0 := by
  let R:=fun i j:Ix3=>X i*(Ω i j*X j)
  have row (i j:Ix3):R j i= -R i j:=by
    unfold R
    rw [sk j i];ring
  have swap:(∑ i,∑ j,R i j)=∑ i,∑ j,-R i j:=by
    calc
      _=∑i,∑j,R j i:=Finset.sum_comm
      _=_:=by apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro j hj;exact row i j
  simp only [Finset.sum_neg_distrib] at swap
  change (∑i,X i*∑j,Ω i j*X j)=0
  simp_rw [Finset.mul_sum]
  change (∑i,∑j,R i j)=0
  linarith only [swap]

def c30rSymmetricKillingShape (h:SpatialCov2) (X:SpaceModel→Ix3→ℝ) (Ω:Matrix Ix3 Ix3 ℝ) (N:ℝ) (b:SpaceModel):Matrix Ix3 Ix3 ℝ:=
  let A:=h b*(c30rRawSpatialShiftGradient h X b+c30rVerticalBracketCorrection (X b) Ω)
  (-(2*N)⁻¹) • (A+A.transpose)

/-- In any real original spatial chart, the manuscript's stationary
shape formula NK=-sym D^h X-X sym Z has exactly the trace of the
actual shift divergence; no orthonormal-coordinate assumption. -/
theorem c30rOriginalKillingShapeTrace (h:SpatialCov2) (X:SpaceModel→Ix3→ℝ) (b:SpaceModel)
    (sym:(h b).transpose=h b) (inv:IsUnit (h b).det) (Ω:Matrix Ix3 Ix3 ℝ) (sk:∀i j,Ω i j= -Ω j i) (N:ℝ) (pos:0<N) :
    N*Matrix.trace ((h b)⁻¹*c30rSymmetricKillingShape h X Ω N b)= -actualHorizontalIntrinsicDivergence h X b := by
  let g:=h b
  let U:=c30rRawSpatialShiftGradient h X b+c30rVerticalBracketCorrection (X b) Ω
  let A:=g*U
  have sy:g⁻¹.transpose=g⁻¹:=by rw [Matrix.transpose_nonsing_inv,sym]
  have T:Matrix.trace U=actualHorizontalIntrinsicDivergence h X b:=by
    dsimp only [U];rw [Matrix.trace_add,c30rActualCurvatureTraceFeeVanishes _ _ sk,add_zero];rfl
  have l:Matrix.trace (g⁻¹*A)=Matrix.trace U:=by
    dsimp only [A];rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ inv,Matrix.one_mul]
  have r:Matrix.trace (g⁻¹*A.transpose)=Matrix.trace U:=by
    calc
      _=Matrix.trace (g⁻¹*A.transpose).transpose:=(Matrix.trace_transpose _).symm
      _=Matrix.trace (A*g⁻¹):=by rw [Matrix.transpose_mul,Matrix.transpose_transpose,sy]
      _=Matrix.trace (g⁻¹*A):=Matrix.trace_mul_comm _ _
      _=_:=l
  change N*Matrix.trace (g⁻¹*((-(2*N)⁻¹) • (A+A.transpose)))=_
  rw [Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_add,Matrix.trace_add,l,r,T]
  simp only [smul_eq_mul]
  field_simp [pos.ne'];ring

#print axioms c30rOriginalKillingShapeTrace
end
end EMClassification.Tod4
