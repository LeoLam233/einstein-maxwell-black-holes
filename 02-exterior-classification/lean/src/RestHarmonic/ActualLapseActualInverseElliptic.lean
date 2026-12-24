import integration_tod3.RestActualAtlasFoliationForceContinuous
import integration_tod3.RestActualWrittenFoliationProducer

/-! The inverse principal matrix of the actual written maximal
section is symmetric and positive. This follows from the same
physical ambient orthonormal frame. A positive determinant alone
does not imply or substitute for this quadratic control. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_orthonormal_frame_produces_positive_inverse_quadratic
    (h E : Matrix Ix3 Ix3 ℝ) (G : E.transpose*h*E=1) (D : IsUnit h.det)
    (v : Ix3→ℝ) (v0 : v≠0) : 0<spinPhysicalQuadratic h⁻¹ v := by
  have U : IsUnit E.det := by
    apply isUnit_iff_ne_zero.mpr
    intro K
    have J := congrArg Matrix.det G
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,K,zero_mul,zero_mul,Matrix.det_one] at J
    exact zero_ne_one J
  have UT : IsUnit E.transpose.det := by rw [Matrix.det_transpose]; exact U
  have EAt : E.transpose⁻¹*(E.transpose*h*E)=E.transpose⁻¹ := by rw [G,mul_one]
  have eq : h*E=E.transpose⁻¹ := by
    rw [←mul_assoc,←mul_assoc,Matrix.nonsing_inv_mul _ UT,one_mul] at EAt
    exact EAt
  have J : h*(E*E.transpose)=1 := by
    rw [←mul_assoc,eq,Matrix.nonsing_inv_mul _ UT]
  have matchInv : h⁻¹=E*E.transpose := by
    calc
      h⁻¹=h⁻¹*(h*(E*E.transpose)) := by rw [J,mul_one]
      _=E*E.transpose := by rw [←mul_assoc,Matrix.nonsing_inv_mul _ D,one_mul]
  let w := E.transpose *ᵥ v
  have w0 : w≠0 := by
    intro Z
    have R : E.transpose⁻¹ *ᵥ w=v := by
      unfold w
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ UT,Matrix.one_mulVec]
    rw [Z,Matrix.mulVec_zero] at R
    exact v0 R.symm
  have Q : spinPhysicalQuadratic (E*E.transpose) v=∑ i : Ix3,(w i)^2 := by
    simp only [spinPhysicalQuadratic,w,Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,
      dotProduct,Fin.sum_univ_three]
    ring
  rw [matchInv,Q]
  obtain ⟨j,j0⟩ : ∃ j : Ix3,w j≠0 := by
    by_contra! N
    apply w0
    exact funext N
  exact (sq_pos_of_ne_zero j0).trans_le
    (Finset.single_le_sum (fun i _=>sq_nonneg (w i)) (Finset.mem_univ j))

theorem RestMassActualAtlasFoliationChart.actual_inverse_elliptic
    {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y} {N Q : Y→ℝ} {p : Y}
    (C : RestMassActualAtlasFoliationChart A N Q p) (x : SpaceModel) (hx : x∈(A.chart p).target) :
    (∀ i j,(A.metric p x)⁻¹ i j=(A.metric p x)⁻¹ j i) ∧
    ∀ v : Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (A.metric p x)⁻¹ v := by
  let z := restTimeWrittenSlice C.τ x
  obtain ⟨e,_,eS,O⟩ := C.W.adapted z (C.along hx)
  let E : Matrix Ix3 Ix3 ℝ := Matrix.of (fun i j=>e j.succ i.succ)
  let h := A.metric p x
  have T : h.transpose=h := C.actual_induced_metric_symmetric x hx
  have S : h⁻¹.transpose=h⁻¹ := by rw [Matrix.transpose_nonsing_inv,T]
  have col (j : Ix3) : restSpatialToSpaceTime (WithLp.toLp 2 (fun i=>E i j))=e j.succ := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun a=>?_) i
    · exact (eS j).symm
    · rfl
  have G : E.transpose*h*E=1 := by
    ext i j
    have F := rest_mass_actual_spatial_lift_pair_only_true_spatial_block C.W.metric z
      (WithLp.toLp 2 (fun a=>E a i)) (WithLp.toLp 2 (fun a=>E a j))
    rw [col i,col j,O] at F
    have R : restMassPhysicalSpatialBlock C.W.metric z=h := (C.hReads hx).symm
    rw [R] at F
    have D : normDFrame i.succ j.succ=(1:Matrix Ix3 Ix3 ℝ) i j := by
      by_cases m : i=j
      · subst j
        simp [normDFrame,normFrameSign]
      · simp [normDFrame,m]
    rw [←D,F]
    unfold endMatrixPair
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>by ring))
  exact ⟨fun i j=>congrArg (fun X : Matrix Ix3 Ix3 ℝ=>X j i) S,
    rest_mass_actual_orthonormal_frame_produces_positive_inverse_quadratic h E G
      (isUnit_iff_ne_zero.mpr (A.metricPositive p x hx).ne')⟩

#print axioms rest_mass_actual_orthonormal_frame_produces_positive_inverse_quadratic
#print axioms RestMassActualAtlasFoliationChart.actual_inverse_elliptic
end
end EMClassification.Tod3.RestHarmonic
