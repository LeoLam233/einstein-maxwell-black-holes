
import C30RTod5TheOriginalPrimitiveAndTheSameElectrovacFieldsPayTheirShiftedKillingAndHodgeRowsR2
import integration_tod3.StationaryActualCoordinateExterior

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)}

structure C30RTod5TrueClosedChartTwoAt (B : Cov2) (z : SpaceTimeModel) : Prop where
  regular : DifferentiableAt ℝ (chartB B) z
  alternating : ∀ u v,chartB B z u v= -chartB B z v u
  closed : ∀ i j k,exteriorDerivative B z i j k=0

private theorem c30rTod5_true_matrix_slot_smul_fixed_at
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : SpaceTimeModel→ℝ} {z : SpaceTimeModel} (d : DifferentiableAt ℝ f z) (b : B) :
    DifferentiableAt ℝ (fun y=>f y • b) z :=
  d.smul (differentiableAt_const b)

/-- Closedness is transferred with the actual nonlinear Jacobian
and its symmetric Hessian. The derivative input is the old true
tensor's first jet, and the skew property remains that of this
same physical bilinear form on all real tangent vectors. -/
theorem c30rTod5_actual_closed_tensor_gives_its_full_real_native_chart_book
    (B : Cov2) (F : SpaceTimeModel→SpaceTimeModel) (z : SpaceTimeModel)
    (hF : ContDiffAt ℝ 2 F z)
    (dB : ∀ i j,DifferentiableAt ℝ (fun y=>B y i j) (F z))
    (aB : (B (F z)).transpose= -B (F z))
    (cB : ∀ i j k,exteriorDerivative B (F z) i j k=0) :
    C30RTod5TrueClosedChartTwoAt (actualCoordinatePull F B) z := by
  let A := actualCoordinatePull F B
  let J := actualChartJacobian F
  let P := fun y=>B (F y)
  have df := hF.differentiableAt (by norm_num)
  have jD (i j : Ix4) : DifferentiableAt ℝ (fun y=>J y i j) z :=
    actual_chartJacobian_slot_C2 F z hF i j
  have pD (i j : Ix4) : DifferentiableAt ℝ (fun y=>P y i j) z :=
    (dB i j).comp z df
  have aD (i j : Ix4) : DifferentiableAt ℝ (fun y=>A y i j) z :=
    actual_matrixChartDiff_mul (fun y=>(J y).transpose*P y) J z
      (actual_matrixChartDiff_mul (fun y=>(J y).transpose) P z (fun i j=>jD j i) pD)
      jD i j
  have sym : (A z).transpose= -A z := by
    change ((J z).transpose*P z*J z).transpose= -((J z).transpose*P z*J z)
    change (P z).transpose= -P z at aB
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,aB,
      Matrix.mul_assoc,Matrix.neg_mul,Matrix.mul_neg]
  have sk (i j : Ix4) : A z i j= -A z j i :=
    congrArg (fun R : R4=>R j i) sym
  refine ⟨?_,?_ ,?_⟩
  · let entry (i j : Ix4) (y : SpaceTimeModel) : ChartBilinear :=
      A y i j • (axisRead i).smulRight (axisRead j)
    let row (i : Ix4) (y : SpaceTimeModel) : ChartBilinear := ∑ j : Ix4,entry i j y
    have de (i j : Ix4) : DifferentiableAt ℝ (entry i j) z :=
      c30rTod5_true_matrix_slot_smul_fixed_at (B:=ChartBilinear) (aD i j)
        ((axisRead i).smulRight (axisRead j))
    have dr (i : Ix4) : DifferentiableAt ℝ (row i) z :=
      DifferentiableAt.fun_sum (𝕜:=ℝ) (E:=SpaceTimeModel) (F:=ChartBilinear) (x:=z)
        (u:=Finset.univ) (A:=entry i) (fun j _=>de i j)
    have dt : DifferentiableAt ℝ (fun y : SpaceTimeModel=>∑ i : Ix4,row i y) z :=
      DifferentiableAt.fun_sum (𝕜:=ℝ) (E:=SpaceTimeModel) (F:=ChartBilinear) (x:=z)
        (u:=Finset.univ) (A:=row) (fun i _=>dr i)
    exact dt
  · intro u v
    change chartB A z u v= -chartB A z v u
    rw [chartB_eval,chartB_eval]
    calc
      _ = ∑ i,∑ j,-(A z j i*(v j*u i)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [sk i j]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_neg_distrib]
  · intro i j k
    rw [actual_coordinate_exteriorDerivative_pull B F z hF dB aB i j k]
    simp only [coordinatePullThree,cB,mul_zero,Finset.sum_const_zero]

theorem c30rTod5_one_true_complex_Maxwell_tensor_gives_both_closed_native_real_forms
    (Z : SpaceTimeModel→Two) (F : SpaceTimeModel→SpaceTimeModel)
    (z : SpaceTimeModel) (hf : ContDiffAt ℝ 2 F z)
    (hZ : C30RTod5TrueComplexMaxwellJetAt Z (F z)) :
    C30RTod5TrueClosedChartTwoAt (actualCoordinatePull F (readRealTwo Z)) z ∧
    C30RTod5TrueClosedChartTwoAt (actualCoordinatePull F (readImagTwo Z)) z := by
  obtain ⟨hR,hI⟩ := actual_complex_closed_gives_real_pair Z (F z) hZ.regular hZ.closed
  have skR : (readRealTwo Z (F z)).transpose= -readRealTwo Z (F z) := by
    ext i j
    have r := congrArg Complex.re (hZ.alternating j i)
    change (Z (F z) j i).re= -(Z (F z) i j).re
    simpa only [Complex.neg_re] using r
  have skI : (readImagTwo Z (F z)).transpose= -readImagTwo Z (F z) := by
    ext i j
    have r := congrArg Complex.im (hZ.alternating j i)
    change (Z (F z) j i).im= -(Z (F z) i j).im
    simpa only [Complex.neg_im] using r
  exact ⟨c30rTod5_actual_closed_tensor_gives_its_full_real_native_chart_book (readRealTwo Z) F z hf
      (fun i j=>Complex.reCLM.differentiableAt.comp (F z) (hZ.regular i j)) skR hR,
    c30rTod5_actual_closed_tensor_gives_its_full_real_native_chart_book (readImagTwo Z) F z hf
      (fun i j=>Complex.imCLM.differentiableAt.comp (F z) (hZ.regular i j)) skI hI⟩

/-- All four original forms in one chart and gauge: the duals are
the already registered imaginary parts, not independently supplied
fields with a separately imposed homogeneous equation. -/
theorem c30rTod5_the_same_registered_electrovac_room_gives_all_four_real_closed_native_books
    {q : H.outside} (W : ActualAffinePhysicalBox H q)
    (Q : ActualNormalizedErnstPotentials H) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    (l : SpaceTimeModel→V4) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i,translationInvariantOn (eAxis 0) (fun y=>l y i) W.dom)
    (F : SpaceTimeModel→SpaceTimeModel) (z : SpaceTimeModel)
    (hF : ContDiffAt ℝ 2 F z) (hx : F z∈W.dom)
    (χ0 : chiAngle (W.c30rU Q (F z)) (Real.arccos s)≠0) :
    let t := Real.arccos s
    let Z₁ := W.c30rFirst Q l t
    let Z₂ := W.c30rSecond Q l t
    C30RTod5TrueClosedChartTwoAt (actualCoordinatePull F (readRealTwo Z₁)) z ∧
    C30RTod5TrueClosedChartTwoAt (actualCoordinatePull F (readImagTwo Z₁)) z ∧
    C30RTod5TrueClosedChartTwoAt (actualCoordinatePull F (readRealTwo Z₂)) z ∧
    C30RTod5TrueClosedChartTwoAt (actualCoordinatePull F (readImagTwo Z₂)) z := by
  intro t Z₁ Z₂
  obtain ⟨_,_,_,_,b₁,b₂,_,_⟩ :=
    c30rTod5_actualBoxSuppliesItsOwnShiftedKillingAndHodgeRows W Q s hs l orient good st (F z) hx χ0
  obtain ⟨real₁,imag₁⟩ := c30rTod5_one_true_complex_Maxwell_tensor_gives_both_closed_native_real_forms Z₁ F z hF b₁
  obtain ⟨real₂,imag₂⟩ := c30rTod5_one_true_complex_Maxwell_tensor_gives_both_closed_native_real_forms Z₂ F z hF b₂
  exact ⟨real₁,imag₁,real₂,imag₂⟩

#print axioms c30rTod5_the_same_registered_electrovac_room_gives_all_four_real_closed_native_books
end
end EMClassification.Tod4
