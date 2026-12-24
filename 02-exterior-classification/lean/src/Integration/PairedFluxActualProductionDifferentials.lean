import integration_tod3.PairedFluxActualNormalPotentialRows
import integration_tod3.PairedFluxActualKillingLapseDerivative

/-! Same-field production of the four differential rows in C30R
(paired-data) and the horizontal Killing row consumed by Gauss.
No integration, positivity estimate, or smallness enters here. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

theorem actual_normal_frame_pulled_bilinear_on_columns
    (F : Cov2) (x : SpaceTimeModel) (V : Ix4→SpaceTimeModel) (i j : Ix4) :
    let J := (normFrameRows V).transpose
    (J.transpose*F x*J) i j=chartB F x (V i) (V j) := by
  intro J
  unfold J
  rw [Matrix.transpose_transpose]
  exact norm_frame_pull_reads_actual_cov F x V i j

theorem actual_paired_same_field_differentials_and_Gauss_Killing_row
    (G F F₁ : Cov2) (h : SpatialCov2) (e : Ix3→SpaceTimeModel→SpaceTimeModel)
    (n Y : SpaceTimeModel→SpaceTimeModel) (π : SpaceTimeModel→L[ℝ]SpaceModel)
    (x : SpaceTimeModel) (p b N t : SpaceModel→ℝ) (X c : V3) (K : M3)
    (a j : ℝ) (s : ℝ) (hs : s=1 ∨ s= -1) (hg : (G x).det<0)
    (normal : h (π x)=1)
    (M : MetricConnectionAt G x)
    (yd : DifferentiableAt ℝ Y x) (nd : DifferentiableAt ℝ n x)
    (pd : DifferentiableAt ℝ p (π x)) (Nd : DifferentiableAt ℝ N (π x))
    (hk : ∀ A B,chartB G x (normChartNabla G Y x A) B+
      chartB G x A (normChartNabla G Y x B)=0)
    (normG : (fun y=>chartB G y (n y) (n y))=ᶠ[𝓝 x](fun _=> (-1:ℝ)))
    (lapseG : (N ∘ π)=ᶠ[𝓝 x](fun y=> -chartB G y (Y y) (n y)))
    (P : ∀ i,π (e i x)=endUnitAxis i)
    (stat : ∀ i,chartTrueFieldBracket Y (e i) x=0)
    (split : Y x=N (π x) • n x+∑ i,X i • e i x)
    (shape : ∀ i k,chartB G x (normChartNabla G n x (e i x)) (e k x)=
      K i k+(N (π x)/2)*horizontalCurvatureMatrix c i k)
    (hJ : let J := (normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose; 0<s*J.det)
    (hMet : let J := (normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose
      ηLorentzFour=J.transpose*G x*J)
    (alt : ∀ i k,F x i k= -F x k i) (alt₁ : ∀ i k,F₁ x i k= -F₁ x k i)
    (hP : ∀ i,normCutSpatialPartial p (π x) i= -chartB F x (Y x) (e i x))
    (hB : ∀ i,normCutSpatialPartial b (π x) i=
      chartB (fun y=>physicalPointDual (G y) (F y) s) x (Y x) (e i x))
    (D : ∀ i k,writtenKillingTwo G Y x i k=2*
      (a*F₁ x i k+j*physicalPointDual (G x) (F₁ x) s i k-
        p (π x)*F x i k+b (π x)*physicalPointDual (G x) (F x) s i k))
    (δ0 : p (π x)+2≠0)
    (threshold : t=ᶠ[𝓝 (π x)](fun y=>(4/5)*(N y/(p y+2)))) :
    let J := (normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose
    let E := actualPairElectricWritten F x J
    let B := actualPairMagneticWritten G F x J s
    let E₁ := actualPairElectricWritten F₁ x J
    let B₁ := actualPairMagneticWritten G F₁ x J s
    let V := (b (π x)) • E-(-p (π x)) • B-qRaw a j E₁ B₁
    let δ := (p (π x)+2)⁻¹
    let dp := actualNativeFrameD h p (π x)
    let db := actualNativeFrameD h b (π x)
    let dn := actualNativeFrameD h N (π x)
    let dt := actualNativeFrameD h t (π x)
    (dp=N (π x) • E-cross3 X B) ∧
    (db=(-N (π x)) • B-cross3 X E) ∧
    (dn=p (π x) • E-matrixAt K X-(b (π x)) • B-pRaw a j E₁ B₁-
      (N (π x)/2) • cross3 X c) ∧
    (dt=((4/5)*δ) • (dn-(N (π x)*δ) • dp)) ∧
    ∀ i k,chartB G x (normChartNabla G (e k) x (Y x)) (e i x)= -horizontalCurvatureMatrix V i k := by
  intro J E B E₁ B₁ V δ dp db dn dt
  obtain ⟨DP,DB⟩ := actual_paired_potential_differentials_from_real_normal_Maxwell
    G F h e n Y π x p b (N (π x)) X s hs hg normal split hJ hMet alt hP hB
  obtain ⟨Kmix,Ksp⟩ := actual_shiftedKilling_normal_frame_rows G F F₁ Y x J s (p (π x)) (b (π x))
    a j hs hg hJ hMet alt alt₁ D
  have mix (i : Ix3) :
      chartB (writtenKillingTwo G Y) x (e i x) (n x)/2=
        -p (π x)*E i+b (π x)*B i+a*E₁ i+j*B₁ i := by
    have r := actual_normal_frame_pulled_bilinear_on_columns (writtenKillingTwo G Y) x
      (actualHorizontalGaussFullFrame e n x) i.succ 0
    change (J.transpose*writtenKillingTwo G Y x*J) i.succ 0=
      chartB (writtenKillingTwo G Y) x (e i x) (n x) at r
    rw [←r]
    exact Kmix i
  have DN : dn=p (π x) • E-matrixAt K X-(b (π x)) • B-pRaw a j E₁ B₁-
      (N (π x)/2) • cross3 X c := by
    unfold dn
    rw [actual_normal_frameD_reads_axes h N _ normal,
      actual_lapse_gradient_from_same_Killing_and_normal G Y n (fun i=>e i x) π x N X c K
        M yd nd Nd hk normG lapseG P split shape]
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pRaw,Pi.add_apply]
    linear_combination -(mix i)
  refine ⟨DP,DB,DN,actual_true_threshold_differential_from_lapse_and_potential h p N t (π x)
    pd Nd δ0 threshold,?_⟩
  intro i k
  have T : normChartNabla G (e k) x (Y x)=normChartNabla G Y x (e k x) := by
    have H : fderiv ℝ (e k) x (Y x)-fderiv ℝ Y x (e k x)=0 := stat k
    unfold normChartNabla
    rw [sub_eq_zero.mp H,M.torsion (Y x) (e k x)]
  rw [T]
  have r := actual_normal_frame_pulled_bilinear_on_columns (writtenKillingTwo G Y) x
    (actualHorizontalGaussFullFrame e n x) k.succ i.succ
  change (J.transpose*writtenKillingTwo G Y x*J) k.succ i.succ=
    chartB (writtenKillingTwo G Y) x (e k x) (e i x) at r
  rw [actual_writtenKillingTwo_on_real_mixed_directions G Y x _ _ M yd hk] at r
  have B := Ksp k i
  change (J.transpose*writtenKillingTwo G Y x*J) k.succ i.succ/2=
    horizontalCurvatureMatrix V k i at B
  rw [r] at B
  have Kswap : horizontalCurvatureMatrix V k i= -horizontalCurvatureMatrix V i k := by
    fin_cases k <;> fin_cases i <;> simp [horizontalCurvatureMatrix]
  linarith only [B,Kswap]

#print axioms actual_normal_frame_pulled_bilinear_on_columns
#print axioms actual_paired_same_field_differentials_and_Gauss_Killing_row
end
end EMClassification.Tod3.SwitchedFlux