import integration_tod3.SpinActualSpatialChartKoszul

/-! True nonlinear chart transformation of the production
Christoffel, with the Hessian term included. -/
namespace EMClassification.Tod3.SpatialChartCovariance
open Filter Set SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

def actualCoordinatePull (f : SpaceModel→SpaceModel) (g : SpatialCov2) : SpatialCov2 :=
  fun x=>(actualChartJacobian f x).transpose*g (f x)*actualChartJacobian f x

def oldConnectionInNewDirections (f : SpaceModel→SpaceModel) (g : SpatialCov2)
    (x : SpaceModel) (i : Ix3) : Mat :=
  ∑ a,actualChartJacobian f x a i • connectionSlots g (f x) a

theorem actual_matrixChartPartial_transpose (A : SpaceModel→Mat)
    (x : SpaceModel) (i : Ix3) :
    matrixChartPartial (fun y=>(A y).transpose) x i=(matrixChartPartial A x i).transpose := by
  rfl

theorem actual_matrixChartPartial_comp (A : SpaceModel→Mat)
    (f : SpaceModel→SpaceModel) (x : SpaceModel) (i : Ix3)
    (hf : DifferentiableAt ℝ f x)
    (hA : ∀ a b,DifferentiableAt ℝ (fun y=>A y a b) (f x)) :
    matrixChartPartial (fun y=>A (f y)) x i=
      ∑ a,actualChartJacobian f x a i • matrixChartPartial A (f x) a := by
  ext a b
  simp only [matrixChartPartial,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact actual_scalarChartPartial_comp f (fun y=>A y a b) x i hf (hA a b)

theorem actual_matrixChartDiff_mul (A B : SpaceModel→Mat) (x : SpaceModel)
    (hA : ∀ a b,DifferentiableAt ℝ (fun y=>A y a b) x)
    (hB : ∀ a b,DifferentiableAt ℝ (fun y=>B y a b) x) (a b : Ix3) :
    DifferentiableAt ℝ (fun y=>(A y*B y) a b) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum (fun c (_ : c∈Finset.univ)=>(hA a c).mul (hB c b))

theorem actual_chartJacobian_slot_C2
    (f : SpaceModel→SpaceModel) (x : SpaceModel)
    (hf : ContDiffAt ℝ 2 f x) (a b : Ix3) :
    DifferentiableAt ℝ (fun y=>actualChartJacobian f y a b) x := by
  have A : ContDiffAt ℝ 2 (fun y=>f y a) x := (axisRead a).contDiff.contDiffAt.comp x hf
  exact actual_normCutSpatialPartial_of_C2 _ x A b

theorem actual_chartJacobian_hessian_symmetric
    (f : SpaceModel→SpaceModel) (x : SpaceModel)
    (hf : ContDiffAt ℝ 2 f x) (a b c : Ix3) :
    matrixChartPartial (actualChartJacobian f) x b a c=
      matrixChartPartial (actualChartJacobian f) x c a b := by
  have A : ContDiffAt ℝ 2 (fun y=>f y a) x := (axisRead a).contDiff.contDiffAt.comp x hf
  exact actual_scalarChartPartial_second_symm _ x A b c

theorem actual_connectionSlots_compatible (g : SpatialCov2) (x : SpaceModel)
    (u : IsUnit (g x).det) (h : ∀ᶠ y in 𝓝 x,(g y).transpose=g y) (i : Ix3) :
    matrixChartPartial g x i=(connectionSlots g x i).transpose*g x+g x*connectionSlots g x i :=
  actual_native_spin_metric_compatible g i x u h

theorem actual_spatial_Christoffel_torsion_of_germ
    (g : SpatialCov2) (x : SpaceModel) (h : ∀ᶠ y in 𝓝 x,(g y).transpose=g y)
    (i j a : Ix3) : connectionSlots g x i a j=connectionSlots g x j a i := by
  have L : (fun y=>g y i j)=ᶠ[𝓝 x](fun y=>g y j i) :=
    h.mono (fun y e=>congrArg (fun M : Mat=>M j i) e)
  have d (k : Ix3) : normCutSpatialPartial (fun y=>g y i j) x k=
      normCutSpatialPartial (fun y=>g y j i) x k := by
    unfold normCutSpatialPartial
    rw [L.fderiv_eq]
  unfold connectionSlots actualNativeSpinGamma
  rw [norm_original_true_spatial_Christoffel_axes,norm_original_true_spatial_Christoffel_axes]
  apply Finset.sum_congr rfl
  intro b _
  rw [d,add_comm]

theorem actual_coordinate_Christoffel_gauge
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (x : SpaceModel)
    (hf : ContDiffAt ℝ 2 f x)
    (hJ : IsUnit (actualChartJacobian f x).det)
    (hG : ∀ᶠ y in 𝓝 (f x),(g y).transpose=g y)
    (hG0 : IsUnit (g (f x)).det)
    (hGd : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) (f x))
    (i : Ix3) :
    connectionSlots (actualCoordinatePull f g) x i=
      gaugeΓ (actualChartJacobian f x) (actualChartJacobian f x)⁻¹
        (oldConnectionInNewDirections f g x i) (matrixChartPartial (actualChartJacobian f) x i) := by
  let J := actualChartJacobian f
  let R := (J x)⁻¹
  let G := fun y=>g (f y)
  let g' := actualCoordinatePull f g
  let C := oldConnectionInNewDirections f g x
  let U := matrixChartPartial J x
  let A := fun d=>gaugeΓ (J x) R (C d) (U d)
  have gSymm : (G x).transpose=G x := hG.self_of_nhds
  have Jd : ∀ a b,DifferentiableAt ℝ (fun y=>J y a b) x := actual_chartJacobian_slot_C2 f x hf
  have fd := hf.differentiableAt (by decide)
  have Gd (a b : Ix3) : DifferentiableAt ℝ (fun y=>G y a b) x := (hGd a b).comp x fd
  have hJR : J x*R=1 := Matrix.mul_nonsing_inv _ hJ
  have hInv : IsUnit (g' x).det := by
    change IsUnit ((J x).transpose*G x*J x).det
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact (hJ.mul hG0).mul hJ
  have sG : ∀ a b,g' x a b=g' x b a := by
    have s : (g' x).transpose=g' x := by
      change ((J x).transpose*G x*J x).transpose=(J x).transpose*G x*J x
      simp only [Matrix.transpose_mul,Matrix.transpose_transpose,gSymm,mul_assoc]
    exact fun a b=>congrArg (fun M : Mat=>M b a) s
  have mG (d : Ix3) : matrixChartPartial G x d=(C d).transpose*G x+G x*C d := by
    rw [actual_matrixChartPartial_comp g f x d fd hGd]
    simp only [actual_connectionSlots_compatible g (f x) hG0 hG]
    unfold C oldConnectionInNewDirections G
    simp only [Matrix.transpose_sum,Matrix.transpose_smul,Matrix.sum_mul,Matrix.mul_sum,
      smul_mul_assoc,mul_smul_comm,smul_add,Finset.sum_add_distrib]
  have hCompat : compatibleMatricesAt g' x A := by
    intro d a b
    have D :
        matrixChartPartial g' x d=
          (U d).transpose*G x*J x+(J x).transpose*((C d).transpose*G x+G x*C d)*J x+
            (J x).transpose*G x*U d := by
      change matrixChartPartial (fun y=>(J y).transpose*G y*J y) x d=_
      rw [actual_matrixChartPartial_mul (fun y=>(J y).transpose*G y) J x d
        (actual_matrixChartDiff_mul _ _ x (fun a b=>Jd b a) Gd) Jd,
        actual_matrixChartPartial_mul (fun y=>(J y).transpose) G x d (fun a b=>Jd b a) Gd,
        actual_matrixChartPartial_transpose J x d,mG d]
      unfold U
      noncomm_ring
    have S := D.trans (actual_gaugeΓ_metric_compatibility (J x) R (G x) (C d) (U d) hJR)
    have T := congrArg (fun M : Mat=>M a b) S
    change (matrixChartPartial g' x d) a b=((A d).transpose*g' x+g' x*(A d)) a b at T
    simpa only [matrixChartPartial,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,
      Matrix.transpose_apply,←Finset.sum_add_distrib] using T
  have hT : torsionMatricesFree A :=
    actual_matrix_gauge_torsion (J x) R (connectionSlots g (f x)) U
      (actual_spatial_Christoffel_torsion_of_germ g (f x) hG)
      (fun a b c=>actual_chartJacobian_hessian_symmetric f x hf c a b)
  exact (actual_compatible_torsion_matrix_isChristoffel g' x A hInv sG hCompat hT i).symm

#print axioms actual_matrixChartPartial_comp
#print axioms actual_chartJacobian_hessian_symmetric
#print axioms actual_coordinate_Christoffel_gauge
end
end EMClassification.Tod3.SpatialChartCovariance