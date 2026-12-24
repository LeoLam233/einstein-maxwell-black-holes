import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_NORMAL_TANGENT_FRAME_READS_AMBIENT_DIVERGENCE_AS_THE_NATIVE_SHAPE_TRACE_R2
import TOD4_HORIZONTAL_RAYCHAUDHURI_FRAME_R2
import TOD4_GRAPH_ACTUAL_TILTED_NATIVE_SHAPE_PRODUCER

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_native_frame_matrices_read_the_true_bilinear_slots
    (G : Cov2) (x : SpaceTimeModel) (e f : Ix4→SpaceTimeModel) (i j : Ix4) :
    ((Matrix.of fun a b=>e b a).transpose*G x*(Matrix.of fun a b=>f b a)) i j=
      chartB G x (e i) (f j) := by
  rw [Matrix.mul_apply,chartB_eval]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem actualGraph_native_connection_matrix_reads_each_true_frame_column
    (A : SpaceTimeModel→L[ℝ]SpaceTimeModel) (e : Ix4→SpaceTimeModel) :
    fluxTransferMatrix A*(Matrix.of fun i j=>e j i)=Matrix.of fun i j=>A (e j) i := by
  ext i j
  change (∑ k : Ix4,fluxTransferMatrix A i k*e j k)=A (e j) i
  have E : A (e j)=∑ k : Ix4,e j k • A (eAxis k) := by
    have t := congrArg A (sum_smul_eAxis (e j)).symm
    simpa only [map_sum,map_smul] using t
  have E' : A (e j) i=∑ k : Ix4,e j k*A (eAxis k) i := by
    have A' := congrArg (fun w : SpaceTimeModel=>axisRead i w) E
    change axisRead i (A (e j))=axisRead i (∑ k : Ix4,e j k • A (eAxis k)) at A'
    rw [map_sum] at A'
    calc
      A (e j) i = axisRead i (A (e j)) := rfl
      _ = ∑ k : Ix4,axisRead i (e j k • A (eAxis k)) := A'
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        change axisRead i (e j k • A (eAxis k)) = e j k * axisRead i (A (eAxis k))
        rw [map_smul,smul_eq_mul]
  rw [E']
  apply Finset.sum_congr rfl
  intro k _
  rw [fluxTransferMatrix_apply]
  change A (eAxis k) i*e j k=e j k*A (eAxis k) i
  exact mul_comm _ _

set_option maxHeartbeats 7700000 in
/-- This is the geometrical end of the true tilted PDE
limit. Its own ambient unit normal has divergence exactly
equal to the same induced shape trace at the actual graph
point. It therefore supplies the maximal-gauge input of the
stationary zero-lapse orbit argument without assuming a
second maximal equation or choosing a different normal. -/
theorem actualGraph_the_true_ambient_unit_extension_normal_divergence_is_the_own_native_immersion_maximal_gauge
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (N : SpaceTimeModel→SpaceTimeModel) (x : SpaceModel)
    (M : MetricConnectionAt G (j x)) (jC : ContDiffAt ℝ (1+1) j x) (ND : DifferentiableAt ℝ N (j x))
    (ambient : ∀ᶠ q in 𝓝 (j x),chartB G q (N q) (N q)= -1)
    (ortho : ∀ᶠ y in 𝓝 x,∀ v,chartB G (j y) (N (j y)) (fderiv ℝ j y v)=0)
    (pd : IsUnit (actualGraphImmersionNativeH G j x).det) :
    chartVectorDivergence G N (j x)=actualGraphImmersionMaximalGauge G j (N∘j) x := by
  let z := j x
  let n := N∘j
  let J := fderiv ℝ j x
  let A := chartCovariantVectorSlot G N z
  let e : Ix4→SpaceTimeModel := Fin.cases (N z) (fun i=>J (endUnitAxis i))
  let C : Matrix Ix4 Ix4 ℝ := Matrix.of fun i k=>e k i
  let h := actualGraphImmersionNativeH G j x
  let k := actualGraphImmersionNativeK G j n x
  have gram : C.transpose*G z*C=actualGraphOneAxisBlock (-1) h := by
    ext i j'
    rw [actualGraph_native_frame_matrices_read_the_true_bilinear_slots G z e e i j']
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j'=>?_) j'
    · exact ambient.self_of_nhds
    · exact ortho.self_of_nhds (endUnitAxis j')
    · change chartB G z (J (endUnitAxis i)) (N z)=0
      rw [M.symm]
      exact ortho.self_of_nhds (endUnitAxis i)
    · rfl
  have read (i j' : Ix4) :
      (C.transpose*G z*fluxTransferMatrix A*C) i j'=chartB G z (e i) (A (e j')) := by
    rw [Matrix.mul_assoc (C.transpose*G z),actualGraph_native_connection_matrix_reads_each_true_frame_column A e]
    exact actualGraph_native_frame_matrices_read_the_true_bilinear_slots G z e (A∘e) i j'
  have normal0 : (C.transpose*G z*fluxTransferMatrix A*C) 0 0=0 := by
    rw [read]
    exact actualUnitNormal_nabla_is_horizontal G N z (N z) M ND ambient
  have jD : DifferentiableAt ℝ j x := jC.differentiableAt (by decide)
  have nD : DifferentiableAt ℝ n x := ND.comp x jD
  have pull (u : SpaceModel) : normCutPullNabla G j n x u=A (J u) := by
    change fderiv ℝ n x u+chartGamma G z (J u) (N z)=fderiv ℝ N z (J u)+chartGamma G z (J u) (N z)
    rw [(ND.hasFDerivAt.comp x jD.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  have spatial (i j' : Ix3) : (C.transpose*G z*fluxTransferMatrix A*C) i.succ j'.succ=k i j' := by
    rw [read]
    change chartB G z (J (endUnitAxis i)) (A (J (endUnitAxis j')))=k i j'
    rw [←pull (endUnitAxis j'),M.symm]
    have E := norm_cut_normal_pairing_transport G j n x (endUnitAxis j') (endUnitAxis i)
      M jC nD (ortho.mono (fun _ Z=>Z (endUnitAxis i)))
    change _=k j' i at E
    exact E.trans (actualGraph_immersion_same_shape_symmetry G j n x (endUnitAxis j') (endUnitAxis i) M jC)
  rw [chartVectorDivergence_isTrace G N z ND]
  exact (actualGraph_the_true_ambient_trace_equals_the_induced_shape_contraction_in_its_unit_normal_and_physical_tangent_frame
    (G z) C (fluxTransferMatrix A) h k pd gram normal0 spatial).trans
      (actualGraph_same_maximal_gauge_is_induced_shape_trace G j n x M jC).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_native_frame_matrices_read_the_true_bilinear_slots
#print axioms EMClassification.Tod4.actualGraph_native_connection_matrix_reads_each_true_frame_column
#print axioms EMClassification.Tod4.actualGraph_the_true_ambient_unit_extension_normal_divergence_is_the_own_native_immersion_maximal_gauge
