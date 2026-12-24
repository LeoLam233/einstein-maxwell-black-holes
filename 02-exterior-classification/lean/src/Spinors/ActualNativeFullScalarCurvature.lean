import integration_tod3.SpinActualNativeParallelForcesFlat

/-! Genuine scalar curvature in an arbitrary written h-chart. The
earlier normal-coordinate scalar reads the right quantity only
where h=I. Here both inverse-metric contractions are obtained from
the same actual orthonormal frame and original coordinate Riemann
matrices, including the exact reduction to the normal chart. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeFramePlaneCurvatureMatrix
    (h : SpatialCov2) (x : SpaceModel) (a b : Ix3) : SpinRealMatrix :=
  let F := actualSpinFrame (h x)
  let P := actualSpinCoframe (h x)
  ∑ i : Ix3,∑ j : Ix3,(F i a*F j b) • (P*actualNativeOriginalRiemannMatrix h i j x*F)

def actualNativeFullScalarCurvature (h : SpatialCov2) (x : SpaceModel) : ℝ :=
  ∑ i : Ix3,∑ j : Ix3,∑ k : Ix3,actualNativeOriginalRiemannMatrix h i j x i k*((h x)⁻¹) k j

def actualNativeFullPlaneCurvature (h : SpatialCov2) (x : SpaceModel) (p q : Fin 3) : ℝ :=
  actualNativeFramePlaneCurvatureMatrix h x (actualSpinPlane p).1 (actualSpinPlane p).2
    (actualSpinPlane q).2 (actualSpinPlane q).1

theorem actual_spin_matrix_double_frame_trace
    (F P R : SpinRealMatrix) (inv : F*P=1) (i j : Ix3) :
    (∑ a : Ix3,∑ b : Ix3,(F i a*F j b)*(P*R*F) a b)=
      ∑ k : Ix3,R i k*(F*F.transpose) k j := by
  let U := P*R*F
  have E : (∑ a : Ix3,∑ b : Ix3,(F i a*F j b)*U a b)=((F*U)*F.transpose) i j := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm (f:=fun b a : Ix3=>F i a*U a b*F j b)]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have A : (F*U)*F.transpose=R*(F*F.transpose) := by
    calc
      _=(F*P)*R*(F*F.transpose) := by simp only [U,Matrix.mul_assoc]
      _=_ := by rw [inv,Matrix.one_mul]
  rw [E,A,Matrix.mul_apply]

theorem actual_native_true_scalar_curvature_frame_trace
    (h : SpatialCov2) (x : SpaceModel) (sym : ∀ a b,h x a b=h x b a)
    (pos : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) :
    actualNativeFullScalarCurvature h x=
      ∑ a : Ix3,∑ b : Ix3,actualNativeFramePlaneCurvatureMatrix h x a b a b := by
  let F := actualSpinFrame (h x)
  let P := actualSpinCoframe (h x)
  let R := fun i j=>actualNativeOriginalRiemannMatrix h i j x
  have I : F*P=1 := (actual_spin_coframe_dual_exact (h x) sym pos).2
  have J : (h x)⁻¹=F*F.transpose := actual_native_spin_h_inverse_same_frame (h x) sym pos
  unfold actualNativeFullScalarCurvature actualNativeFramePlaneCurvatureMatrix
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  change (∑ i : Ix3,∑ j : Ix3,∑ k : Ix3,R i j i k*((h x)⁻¹) k j)=
    ∑ a : Ix3,∑ b : Ix3,∑ i : Ix3,∑ j : Ix3,(F i a*F j b)*(P*R i j*F) a b
  rw [J]
  simp_rw [←actual_spin_matrix_double_frame_trace F P _ I]
  let U := fun i j a b=>(F i a*F j b)*(P*R i j*F) a b
  change (∑ i : Ix3,∑ j : Ix3,∑ a : Ix3,∑ b : Ix3,U i j a b)=
    ∑ a : Ix3,∑ b : Ix3,∑ i : Ix3,∑ j : Ix3,U i j a b
  calc
    _=(∑ i : Ix3,∑ a : Ix3,∑ j : Ix3,∑ b : Ix3,U i j a b) :=
      Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _=(∑ i : Ix3,∑ a : Ix3,∑ b : Ix3,∑ j : Ix3,U i j a b) :=
      Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>Finset.sum_comm))
    _=(∑ a : Ix3,∑ i : Ix3,∑ b : Ix3,∑ j : Ix3,U i j a b) := Finset.sum_comm
    _=_ := Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)

theorem actual_native_full_scalar_reads_normal_coordinate_value
    (h : SpatialCov2) (x : SpaceModel) (one : h x=1) :
    actualNativeFullScalarCurvature h x=Tod4.actualHorizontalIntrinsicScalar h x := by
  unfold actualNativeFullScalarCurvature Tod4.actualHorizontalIntrinsicScalar
  have I : ((1:SpinRealMatrix)⁻¹)=1 := by
    rw [←Matrix.mul_one ((1:SpinRealMatrix)⁻¹),Matrix.nonsing_inv_mul _ (by simp)]
  rw [one,I]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_endPair_axis_left,Matrix.one_mulVec]
  simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rfl

theorem actual_native_Riemann_coordinate_pair_skew
    (h : SpatialCov2) (x : SpaceModel) (i j : Ix3) :
    actualNativeOriginalRiemannMatrix h j i x= -actualNativeOriginalRiemannMatrix h i j x := by
  ext a b
  change normCutIntrinsicR (normCutIntrinsicGamma h) x (endUnitAxis j) (endUnitAxis i)
    (endUnitAxis b) a= -normCutIntrinsicR (normCutIntrinsicGamma h) x (endUnitAxis i)
      (endUnitAxis j) (endUnitAxis b) a
  simp only [normCutIntrinsicR,PiLp.add_apply,PiLp.sub_apply]
  abel

theorem actual_native_frame_plane_curvature_both_pairs_skew
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sy : ∀ y a b,h y a b=h y b a)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (a b : Ix3) :
    let C := actualNativeFramePlaneCurvatureMatrix h x
    C b a= -C a b ∧ (C a b).transpose= -C a b := by
  dsimp only
  let F := actualSpinFrame (h x)
  let P := actualSpinCoframe (h x)
  let R := fun i j=>actualNativeOriginalRiemannMatrix h i j x
  have sk (i j : Ix3) : (P*R i j*F).transpose= -(P*R i j*F) := by
    rw [←actual_native_spin_frameCurvature_original_Riemann univ isOpen_univ h x
      (mem_univ x) (fun a b=>(H a b).contDiffOn) (fun y _=>sy y) (fun y _=>po y) i j]
    have s (k : Ix3) (y : SpaceModel) :=
      (actual_native_same_h_produces_spin_connection univ isOpen_univ h y (mem_univ y)
        (fun a b=>(H a b).contDiffOn) (fun y _=>sy y) (fun y _=>po y) k).1
    exact eq_neg_of_add_eq_zero_left (actual_native_skew_spin_curvature
      (actualNativeSpinConnection h) s (actual_native_spin_connection_matrix_smooth h H sy po) x i j)
  constructor
  · unfold actualNativeFramePlaneCurvatureMatrix
    change (∑ i : Ix3,∑ j : Ix3,(F i b*F j a) • (P*R i j*F))=
      -(∑ i : Ix3,∑ j : Ix3,(F i a*F j b) • (P*R i j*F))
    rw [Finset.sum_comm (f:=fun i j : Ix3=>(F i b*F j a) • (P*R i j*F)),←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show R j i= -R i j from actual_native_Riemann_coordinate_pair_skew h x i j,
      Matrix.mul_neg,Matrix.neg_mul,smul_neg,mul_comm (F j b)]
  · unfold actualNativeFramePlaneCurvatureMatrix
    change (∑ i : Ix3,∑ j : Ix3,(F i a*F j b) • (P*R i j*F)).transpose=
      -(∑ i : Ix3,∑ j : Ix3,(F i a*F j b) • (P*R i j*F))
    ext m n
    change (∑ i : Ix3,∑ j : Ix3,(F i a*F j b) • (P*R i j*F)) n m=
      (-(∑ i : Ix3,∑ j : Ix3,(F i a*F j b) • (P*R i j*F))) m n
    simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have Q := congrArg (fun M : SpinRealMatrix=>M m n) (sk i j)
    change (P*R i j*F) n m= -(P*R i j*F) m n at Q
    rw [Q,mul_neg]

#print axioms actual_native_true_scalar_curvature_frame_trace
#print axioms actual_native_full_scalar_reads_normal_coordinate_value
#print axioms actual_native_frame_plane_curvature_both_pairs_skew
end
end EMClassification.Tod3.SpinClifford
