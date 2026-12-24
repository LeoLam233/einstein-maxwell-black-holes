import C30RSeatHorizontalSourceMaxwell
import TOD4_HORIZONTAL_ACTUAL_GAUSS_ENERGY_IN_SAME_FRAME_R3
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



open Tod3.PairedGeometry
/-- The unique orientation sign of the true Lorentz normal tetrad,
chosen from its OWN determinant rather than an extra orientation premise. -/
def c30rOrientationOfFrame (J:FourMatrix):ℝ:=if 0<J.det then 1 else -1

theorem c30rRicciNormalContractionIsTheActualFourSquares (A U V:Cov2) (z:SpaceTimeModel) (T:Ix4→SpaceTimeModel)
    (ortho:∀i j,chartB A z (T i) (T j)=normDFrame i j) (det:(A z).det<0)
    (eq:∀i j,ricci A z i j=2*emStress A U z i j+2*emStress A V z i j)
    (ua:∀i j,U z i j= -U z j i) (va:∀i j,V z i j= -V z j i):
    let J:=(normFrameRows T).transpose
    let ε:=c30rOrientationOfFrame J
    let E:=fun Z:Cov2=>sameNormalElectric (J.transpose*Z z*J)
    let B:=fun Z:Cov2=>sameNormalElectric (J.transpose*physicalPointDual (A z) (Z z) ε*J)
    (ε=1 ∨ ε= -1) ∧ 0<ε*J.det ∧
    (∑i:Ix4,∑j:Ix4,ricci A z i j*T 0 i*T 0 j)=sq3 (E U)+sq3 (B U)+(sq3 (E V)+sq3 (B V)) := by
  intro J ε E B
  have gram:=norm_frame_gram_from_actual_ortho A z T ortho
  have detD:normDFrame.det≠0:=by
    have d:=congrArg Matrix.det normDFrame_involution
    rw [Matrix.det_mul,Matrix.det_one] at d;intro a;rw [a,zero_mul] at d;exact zero_ne_one d
  have nj:J.det≠0:=by
    intro j
    have d:=congrArg Matrix.det gram
    change (normFrameRows T*(A z)*(normFrameRows T).transpose).det=normDFrame.det at d
    rw [Matrix.det_mul,show (normFrameRows T).transpose.det=0 from j,mul_zero] at d;exact detD d.symm
  have hs:ε=1 ∨ ε= -1:=by change (if 0<J.det then (1:ℝ) else -1)=1 ∨ _;by_cases h:0<J.det <;> simp [ε,c30rOrientationOfFrame,h]
  have orient:0<ε*J.det:=by
    by_cases h:0<J.det
    · change 0<(if 0<J.det then (1:ℝ) else -1)*J.det;simpa [h] using h
    · change 0<(if 0<J.det then (1:ℝ) else -1)*J.det;simp only [h,ite_false,neg_one_mul,neg_pos];exact lt_of_le_of_ne (le_of_not_gt h) nj
  have hM:ηLorentzFour=J.transpose*(A z)*J:=by
    rw [actualHorizontal_eta_same_frame_metric];simpa only [J,Matrix.transpose_transpose,normFramePullMat] using gram.symm
  have hric:2*normActualHamiltonianRicci A z T 0 0=(∑i:Ix4,∑j:Ix4,(normFramePullMat (normFrameRows T) (U z) i j)^2)+(∑i:Ix4,∑j:Ix4,(normFramePullMat (normFrameRows T) (V z) i j)^2):=
    (actualHorizontal_two_field_Einstein_normal_trace T ortho eq ua va).2
  have sq(Z:Cov2)(alt:∀i j,Z z i j= -Z z j i):(∑i:Ix4,∑j:Ix4,(normFramePullMat (normFrameRows T) (Z z) i j)^2)=2*(sq3 (E Z)+sq3 (B Z)):=by
    simpa only [E,B,J,normFramePullMat,Matrix.transpose_transpose] using actualHorizontal_normal_field_square_in_same_frame (A z) (Z z) J ε hs det orient hM alt
  rw [sq U ua,sq V va] at hric
  have same:normActualHamiltonianRicci A z T 0 0=∑i:Ix4,∑j:Ix4,ricci A z i j*T 0 i*T 0 j:=by
    change normFramePullMat (normFrameRows T) (Matrix.of (ricci A z)) 0 0=_
    rw [norm_frame_pull_reads_actual_cov (fun y=>Matrix.of (ricci A y)) z T 0 0,chartB_eval]
    apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro j hj;change ricci A z i j*(T 0 i*T 0 j)=_;ring
  rw [same] at hric;exact ⟨hs,orient,by linarith only [hric]⟩

#print axioms c30rRicciNormalContractionIsTheActualFourSquares
end
end EMClassification.Tod4
