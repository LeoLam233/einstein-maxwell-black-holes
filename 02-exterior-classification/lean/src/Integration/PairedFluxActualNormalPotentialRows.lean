import integration_tod3.PairedFluxActualShiftedKillingNormalRows
import integration_tod3.SpinActualNativeNormalSpinFrame
import integration_tod3.PairedFluxActualArbitraryBookSwitch
import TOD4_HORIZONTAL_POTGRAD_SAME_FIELD_R2

/-! Actual normal-frame potential derivatives. The initial data are
the real contractions of the same transformed two-form and its
signed physical Hodge dual, with the original p=-A convention. -/
namespace EMClassification.Tod3.SwitchedFlux
open Tod4 SpinClifford PairedGeometry
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_normal_frameD_reads_axes
    (h : SpatialCov2) (f : SpaceModel→ℝ) (y : SpaceModel) (normal : h y=1) :
    actualNativeFrameD h f y=actualNativeScalarAxisDifferential f y := by
  unfold actualNativeFrameD actualNativeFrameCovector actualNativeScalarAxisDifferential
  rw [normal,actual_spin_cholesky_at_identity.2,Matrix.transpose_one,Matrix.one_mulVec]

theorem actual_normal_slot_columns_on_true_vectors
    (e : Ix3→SpaceTimeModel→SpaceTimeModel) (n : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel) (N : ℝ) (X : V3) :
    let V := actualHorizontalGaussFullFrame e n x
    let J := (normFrameRows V).transpose
    (∀ i,J *ᵥ frameUnit i=(V i).ofLp) ∧
    J *ᵥ horizontalFrameY N X=(N • n x+∑ i,X i • e i x : SpaceTimeModel).ofLp := by
  intro V J
  constructor
  · intro i
    ext a
    change (∑ k : Ix4,V k a*frameUnit i k)=V i a
    simp [frameUnit,Pi.single_apply,mul_ite]
  · ext a
    change (∑ k : Ix4,V k a*horizontalFrameY N X k)=
      (N • n x+∑ i,X i • e i x : SpaceTimeModel) a
    rw [Fin.sum_univ_succ]
    simp only [V,actualHorizontalGaussFullFrame,horizontalFrameY,Fin.cases_zero,Fin.cases_succ]
    change n x a*N+(∑ i : Ix3,e i x a*X i)=N*n x a+(∑ i : Ix3,X i*e i x a)
    rw [mul_comm (n x a) N]
    congr 1
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)

theorem actual_paired_potential_differentials_from_real_normal_Maxwell
    (G F : Cov2) (h : SpatialCov2) (e : Ix3→SpaceTimeModel→SpaceTimeModel)
    (n Y : SpaceTimeModel→SpaceTimeModel) (π : SpaceTimeModel→L[ℝ]SpaceModel)
    (x : SpaceTimeModel) (p b : SpaceModel→ℝ)
    (N : ℝ) (X : V3) (s : ℝ) (hs : s=1 ∨ s= -1) (hg : (G x).det<0)
    (normal : h (π x)=1)
    (split : Y x=N • n x+∑ i,X i • e i x)
    (hJ : let J := (normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose; 0<s*J.det)
    (hMet : let J := (normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose
      ηLorentzFour=J.transpose*G x*J)
    (alt : ∀ i j,F x i j= -F x j i)
    (hP : ∀ i,normCutSpatialPartial p (π x) i= -chartB F x (Y x) (e i x))
    (hB : ∀ i,normCutSpatialPartial b (π x) i=
      chartB (fun y=>physicalPointDual (G y) (F y) s) x (Y x) (e i x)) :
    let J := (normFrameRows (actualHorizontalGaussFullFrame e n x)).transpose
    let E := actualPairElectricWritten F x J
    let B := actualPairMagneticWritten G F x J s
    actualNativeFrameD h p (π x)=N • E-cross3 X B ∧
    actualNativeFrameD h b (π x)=(-N) • B-cross3 X E := by
  intro J E B
  obtain ⟨C,W⟩ := actual_normal_slot_columns_on_true_vectors e n x N X
  change J *ᵥ horizontalFrameY N X=(N • n x+∑ i,X i • e i x : SpaceTimeModel).ofLp at W
  have W' : J *ᵥ horizontalFrameY N X=(Y x).ofLp := by rw [W,split]
  have C' (i : Ix3) : J *ᵥ frameUnit i.succ=(e i x).ofLp := C i.succ
  have H (i : Ix3) := actualHorizontalPotGrad_in_normal_frame (G x) (F x) J s N X
    hs hg hJ hMet alt i
  have idP (i : Ix3) : normCutSpatialPartial p (π x) i=
      (N • E-cross3 X B) i := by
    have u := (H i).1
    change frameTwoEval (F x) (J *ᵥ horizontalFrameY N X) (J *ᵥ frameUnit i.succ)=
      horizontalElectricDerivative N X E B i at u
    rw [W',C',←actualHorizontalChartB_frameEval F x (Y x) (e i x)] at u
    rw [hP i,u]
    simp only [horizontalElectricDerivative,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have idB (i : Ix3) : normCutSpatialPartial b (π x) i=
      ((-N) • B-cross3 X E) i := by
    have u := (H i).2
    change frameTwoEval (physicalPointDual (G x) (F x) s)
      (J *ᵥ horizontalFrameY N X) (J *ᵥ frameUnit i.succ)=horizontalMagneticDerivative N X E B i at u
    rw [W',C'] at u
    rw [hB i,actualHorizontalChartB_frameEval _ x (Y x) (e i x)]
    exact u
  rw [actual_normal_frameD_reads_axes h p _ normal,actual_normal_frameD_reads_axes h b _ normal]
  exact ⟨funext idP,funext idB⟩

#print axioms actual_normal_frameD_reads_axes
#print axioms actual_normal_slot_columns_on_true_vectors
#print axioms actual_paired_potential_differentials_from_real_normal_Maxwell
end
end EMClassification.Tod3.SwitchedFlux