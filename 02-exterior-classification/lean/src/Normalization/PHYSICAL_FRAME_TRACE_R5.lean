import TOD2_NORM_PHYSICAL_FRAME_MATRICES_R3
import TOD2_NORM_ACTUAL_CURVATURE_SYMMETRIES_R3
import TOD4_KOMAR_HESSIAN_READ_R2

/-! Actual normal-frame Ricci trace. The scalar equality does
not assign a fake four-index tensor to the original physical data. -/
namespace EMClassification
open Matrix Set Filter Function
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 5000000
local notation "E" => SpaceTimeModel

def normFrameRows (e : Ix4→E) : FrameMat := fun i j=>e i j

def normFrameLinearColumns (A : E→ₗ[ℝ]E) : FrameMat := fun i j=>A (eAxis j) i

def normAxisTrace (A : E→ₗ[ℝ]E) : ℝ := ∑k,A (eAxis k) k

def normCurvatureOnFirst (G : Cov2) (x B C : E) : E→ₗ[ℝ]E where
  toFun a := normChartCurvature G x a B C
  map_add' a b := by
    simp only [normChartCurvature,map_add,_root_.add_apply]
    abel
  map_smul' r a := by
    simp only [normChartCurvature,map_smul,_root_.smul_apply,smul_sub,smul_add,RingHom.id_apply]

def normCurvatureOnMiddle (G : Cov2) (x A C : E) : E→ₗ[ℝ]E where
  toFun b := normChartCurvature G x A b C
  map_add' a b := by
    simp only [normChartCurvature,map_add,_root_.add_apply]
    abel
  map_smul' r a := by
    simp only [normChartCurvature,map_smul,_root_.smul_apply,smul_sub,smul_add,RingHom.id_apply]

theorem norm_full_actual_axis_curvature_trace (G : Cov2) (x u v : E)
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y) :
    normAxisTrace (normCurvatureOnFirst G x v u) = ∑i,∑j,ricci G x i j*u i*v j := by
  have exp (a : Ix4) :
      normChartCurvature G x (eAxis a) v u a =
        ∑j,v j*normChartCurvature G x (eAxis a) (eAxis j) u a := by
    let P := (axisRead a).toLinearMap.comp (normCurvatureOnMiddle G x (eAxis a) u)
    have eq (b : E) : P b=normChartCurvature G x (eAxis a) b u a := rfl
    calc
      _ = P v := (eq v).symm
      _ = P (∑ j,v j • eAxis j) := congrArg P (sum_smul_eAxis v).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul,smul_eq_mul,eq]
  change (∑a,normChartCurvature G x (eAxis a) v u a)=_
  simp_rw [exp]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  have q (j : Ix4) := Tod4.trueCurvatureTrace_reads_ricciWithVector G x u j M.Γ
    (near.mono (fun _ h=>h.torsion))
  simp_rw [q,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem norm_matrix_pair_as_actual_frame_pull (G : FrameMat) (e : Ix4→E) (i j : Ix4) :
    normFramePullMat (normFrameRows e) G i j = ∑ a,∑ b,G a b*e i a*e j b := by
  unfold normFramePullMat
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,normFrameRows]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem norm_frame_pull_reads_actual_cov (G : Cov2) (x : E) (e : Ix4→E) (i j : Ix4) :
    normFramePullMat (normFrameRows e) (G x) i j=chartB G x (e i) (e j) := by
  rw [norm_matrix_pair_as_actual_frame_pull,chartB_eval]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_congr rfl (fun _ _=>by ring)

theorem norm_frame_gram_from_actual_ortho (G : Cov2) (x : E) (e : Ix4→E)
    (ortho : ∀i j,chartB G x (e i) (e j)=normDFrame i j) :
    normFramePullMat (normFrameRows e) (G x)=normDFrame := by
  ext i j
  exact (norm_frame_pull_reads_actual_cov G x e i j).trans (ortho i j)

theorem norm_frame_linear_columns_read (A : E→ₗ[ℝ]E) (v : E) (k : Ix4) :
    A v k=(normFrameLinearColumns A*ᵥ(fun i=>v i)) k := by
  have s := congrArg (axisRead k) (show A v=∑i,v i • A (eAxis i) from by
    conv_lhs => rw [←sum_smul_eAxis v]
    simp only [map_sum,map_smul])
  simp only [map_sum,map_smul,smul_eq_mul] at s
  change _=∑i,normFrameLinearColumns A k i*v i
  exact s.trans (Finset.sum_congr rfl (fun _ _=>mul_comm _ _))

theorem norm_frame_trace_diagonal (A : FrameMat) :
    Matrix.trace (A*normDFrame)=∑i,normFrameSign i*A i i := by
  unfold Matrix.trace Matrix.diag normDFrame
  simp [Matrix.mul_apply,Matrix.diagonal_apply,mul_ite,mul_comm]

theorem norm_frame_trace_reads_actual_connection (G : Cov2) (x : E) (e : Ix4→E)
    (ortho : ∀i j,chartB G x (e i) (e j)=normDFrame i j)
    (A : E→ₗ[ℝ] E) :
    normAxisTrace A=∑i,normFrameSign i*chartB G x (e i) (A (e i)) := by
  let P := normFrameRows e
  let Q := normFrameLinearColumns A
  have gram : normFramePullMat P (G x)=normDFrame := norm_frame_gram_from_actual_ortho G x e ortho
  have gt := norm_frame_change_inverse P (G x) gram
  have du : IsUnit (G x).det := by
    by_contra h
    have Z : (G x).det=0 := by by_contra hn; exact h (isUnit_iff_ne_zero.mpr hn)
    have D := congrArg Matrix.det gram
    have aux : IsUnit normDFrame.det := by
      have v := congrArg Matrix.det normDFrame_involution
      rw [Matrix.det_mul,Matrix.det_one] at v
      apply isUnit_iff_ne_zero.mpr; intro h₀; rw [h₀,zero_mul] at v; exact zero_ne_one v
    simp only [normFramePullMat,Matrix.det_mul,Z,mul_zero,zero_mul] at D
    exact aux.ne_zero D.symm
  have t (i : Ix4) : normFramePullMat P ((G x)*Q) i i=chartB G x (e i) (A (e i)) := by
    rw [norm_matrix_pair_as_actual_frame_pull,chartB_eval]
    simp_rw [norm_frame_linear_columns_read A (e i)]
    simp only [Q, Matrix.mul_apply,Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  calc
    normAxisTrace A = Matrix.trace Q := rfl
    _ = Matrix.trace ((P.transpose*normDFrame*P)*(G x)*Q) := by
      rw [←gt,Matrix.nonsing_inv_mul _ du,one_mul]
    _ = Matrix.trace ((P.transpose*normDFrame)*(P*(G x)*Q)) := by congr 1;noncomm_ring
    _ = Matrix.trace ((P*(G x)*Q)*(P.transpose*normDFrame)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (normFramePullMat P ((G x)*Q)*normDFrame) := by unfold normFramePullMat;congr 1;noncomm_ring
    _ = _ := by rw [norm_frame_trace_diagonal];simp_rw [t]

theorem norm_actual_frame_ricci_trace {G : Cov2} {x : E}
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (e : Ix4→E) (ortho : ∀i j,chartB G x (e i) (e j)=normDFrame i j) (i j : Ix4) :
    normFramePullMat (normFrameRows e) (Matrix.of (ricci G x)) i j =
      ∑a,normFrameSign a * normLowerCurvature G x (e a) (e j) (e i) (e a) := by
  let A := normCurvatureOnFirst G x (e j) (e i)
  have t := (norm_full_actual_axis_curvature_trace G x (e i) (e j) M near).symm
  have t' : normFramePullMat (normFrameRows e) (Matrix.of (ricci G x)) i j=normAxisTrace A := by
    rw [norm_matrix_pair_as_actual_frame_pull]
    exact t
  rw [t',norm_frame_trace_reads_actual_connection G x e ortho A]
  apply Finset.sum_congr rfl
  intro a _
  unfold normLowerCurvature
  rw [M.symm]
  rfl

end
end EMClassification
#print axioms EMClassification.norm_frame_gram_from_actual_ortho
#print axioms EMClassification.norm_frame_trace_reads_actual_connection
#print axioms EMClassification.norm_actual_frame_ricci_trace

