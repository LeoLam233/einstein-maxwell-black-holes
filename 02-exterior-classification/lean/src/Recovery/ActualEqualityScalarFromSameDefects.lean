import integration_tod3.PairedFluxActualProductionDifferentials
import integration_tod3.SpinActualNativeExactElectricParallelFlat
import integration_tod3.RecoveryScalarBranches

/-! C30R (scalarred) and (harmonicu) in the unchanged written
horizontal metric: the Dirac defects erase the shape and both
magnetic fields, recovering d log(p+N)=E and d(p²−N²)=0.
Only connectedness and actual end limits are needed afterward. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SwitchedFlux
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13000000

theorem actual_same_shape_square_zero_iff (K : M3) : matrixSq K=0↔K=0 := by
  constructor
  · intro h
    funext i j
    have Ji : (∑ t : Ix3,K i t*K i t)≤matrixSq K := by
      exact Finset.single_le_sum (fun k _=>Finset.sum_nonneg fun t _=>mul_self_nonneg (K k t))
        (Finset.mem_univ i)
    have Jj : K i j*K i j≤∑ t : Ix3,K i t*K i t :=
      Finset.single_le_sum (fun t _=>mul_self_nonneg (K i t)) (Finset.mem_univ j)
    have Q : (K i j)^2≤0 := by rw [pow_two]; exact Jj.trans (h ▸ Ji)
    have Z : K i j=0 := by
      by_contra hz
      exact (not_lt_of_ge Q) (sq_pos_of_ne_zero hz)
    exact Z
  · rintro rfl
    simp [matrixSq,matrixDot]

theorem actual_zero_spin_defect_reduces_same_physical_differential_rows
    (S : ActualPairSlot) (K : M3) (X E dp dn db : Tangent) (b divE : ℝ)
    (normK : matrixSq K=S.K₂)
    (zero : S.K₂=0 ∧ S.E₁=0 ∧ S.B₁=0 ∧ S.c=0 ∧ S.magnetic=0)
    (dpEq : dp=S.n • E-cross3 X S.magnetic)
    (dbEq : db=(-S.n) • S.magnetic-cross3 X E)
    (dnEq : dn=S.p • E-matrixAt K X-b • S.magnetic-pRaw S.a S.j S.E₁ S.B₁-
      (S.n/2) • cross3 X S.c)
    (divEq : divE=dot3 S.c db) :
    K=0 ∧ dp=S.n • E ∧ dn=S.p • E ∧ db= -cross3 X E ∧ divE=0 := by
  obtain ⟨Kz,Ez,Bz,cz,mz⟩ := zero
  have K0 := (actual_same_shape_square_zero_iff K).mp (normK.trans Kz)
  have C : cross3 X (0 : V3)=0 := by
    funext j
    fin_cases j <;> simp [cross3]
  rw [mz,C,sub_zero] at dpEq
  rw [mz,smul_zero,zero_sub] at dbEq
  rw [K0,mz,Ez,Bz,cz,C] at dnEq
  have A : matrixAt (0:M3) X=0 := by funext j; simp [matrixAt]
  have D : pRaw S.a S.j (0 : V3) (0 : V3)=0 := by simp [pRaw]
  rw [A,D,smul_zero,smul_zero,sub_zero,sub_zero,sub_zero,sub_zero] at dnEq
  rw [cz] at divEq
  have div0 : dot3 (0 : V3) db=0 := by simp [dot3]
  exact ⟨K0,dpEq,dnEq,dbEq,divEq.trans div0⟩

theorem actual_native_frame_gradient_add_written_scalars
    (h : SpatialCov2) (p n : SpaceModel→ℝ) (x : SpaceModel)
    (pd : DifferentiableAt ℝ p x) (nd : DifferentiableAt ℝ n x) :
    actualNativeFrameD h (p+n) x=actualNativeFrameD h p x+actualNativeFrameD h n x := by
  have F : fderiv ℝ (p+n) x=fderiv ℝ p x+fderiv ℝ n x :=
    (pd.hasFDerivAt.add nd.hasFDerivAt).fderiv
  unfold actualNativeFrameD actualNativeFrameCovector normCutSpatialPartial
  rw [F]
  exact Matrix.mulVec_add _ _ _

theorem actual_native_frame_gradient_written_scalar_function
    (h : SpatialCov2) (p : SpaceModel→ℝ) (x : SpaceModel)
    (pd : DifferentiableAt ℝ p x) (F : ℝ→ℝ) (a : ℝ) (D : HasDerivAt F a (p x)) :
    actualNativeFrameD h (F ∘ p) x=a • actualNativeFrameD h p x := by
  have e : fderiv ℝ (F ∘ p) x=a • fderiv ℝ p x := (D.comp_hasFDerivAt x pd.hasFDerivAt).fderiv
  unfold actualNativeFrameD actualNativeFrameCovector normCutSpatialPartial
  rw [e]
  rw [show (fun j : Ix3=>(a • fderiv ℝ p x) (endUnitAxis j))=
    a • (fun j : Ix3=>fderiv ℝ p x (endUnitAxis j)) from rfl,Matrix.mulVec_smul]

theorem actual_native_equality_produces_same_log_electric
    (h : SpatialCov2) (p n : SpaceModel→ℝ) (x : SpaceModel) (E : Tangent)
    (pd : DifferentiableAt ℝ p x) (nd : DifferentiableAt ℝ n x)
    (dp : actualNativeFrameD h p x=n x • E)
    (dn : actualNativeFrameD h n x=p x • E)
    (pos : 0<p x+n x) :
    actualNativeFrameD h (fun y=>Real.log (p y+n y)) x=E := by
  change actualNativeFrameD h (Real.log ∘ (p+n)) x=E
  rw [actual_native_frame_gradient_written_scalar_function h (p+n) x (pd.add nd) Real.log
    (p x+n x)⁻¹ (Real.hasDerivAt_log pos.ne'),actual_native_frame_gradient_add_written_scalars h p n x pd nd,
    dp,dn,←add_smul,smul_smul,add_comm (n x) (p x),inv_mul_cancel₀ pos.ne',one_smul]

theorem actual_native_equality_constant_mass_difference_differential
    (h : SpatialCov2) (p n : SpaceModel→ℝ) (x : SpaceModel) (E : Tangent)
    (pd : DifferentiableAt ℝ p x) (nd : DifferentiableAt ℝ n x)
    (dp : actualNativeFrameD h p x=n x • E)
    (dn : actualNativeFrameD h n x=p x • E)
    (sym : ∀ i j,h x i j=h x j i)
    (positive : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) :
    fderiv ℝ (fun y=>p y^2-n y^2) x=0 := by
  let b := fun y=>p y^2-n y^2
  have D (f : SpaceModel→ℝ) (fd : DifferentiableAt ℝ f x) :
      actualNativeFrameD h (fun y=>f y^2) x=(2*f x) • actualNativeFrameD h f x :=
    actual_native_frame_gradient_written_scalar_function h f x fd (fun z : ℝ=>z^2) (2*f x) (by
      convert (hasDerivAt_pow 2 (f x)) using 1
      norm_num)
  have F : actualNativeFrameD h b x=0 := by
    have L : actualNativeFrameD h b x=
        actualNativeFrameD h (fun y=>p y^2) x-actualNativeFrameD h (fun y=>n y^2) x := by
      unfold actualNativeFrameD actualNativeFrameCovector normCutSpatialPartial
      rw [show fderiv ℝ b x=
        fderiv ℝ (fun y=>p y^2) x-fderiv ℝ (fun y=>n y^2) x from
        ((pd.pow 2).hasFDerivAt.sub (nd.pow 2).hasFDerivAt).fderiv]
      exact Matrix.mulVec_sub _ _ _
    rw [L,D p pd,D n nd,dp,dn,smul_smul,smul_smul,show 2*p x*n x=2*n x*p x by ring,sub_self]
  let R := fderiv ℝ b x
  let v : Tangent := fun j=>R (endUnitAxis j)
  let Q := (actualSpinFrame (h x)).transpose
  let P := (actualSpinCoframe (h x)).transpose
  have F' : Q.mulVec v=0 := F
  have mult : P*Q=1 := by
    dsimp only [P,Q]
    rw [←Matrix.transpose_mul,(actual_spin_coframe_dual_exact (h x) sym positive).2,Matrix.transpose_one]
  have v0 : v=0 := by
    have T := congrArg (P.mulVec) F'
    rw [Matrix.mulVec_mulVec,mult,Matrix.one_mulVec,Matrix.mulVec_zero] at T
    exact T
  change R=0
  ext z
  rw [←sum_smul_endUnitAxis z,map_sum]
  simp only [map_smul,zero_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [show R (endUnitAxis i)=0 from congrFun v0 i,smul_zero]

#print axioms actual_same_shape_square_zero_iff
#print axioms actual_zero_spin_defect_reduces_same_physical_differential_rows
#print axioms actual_native_equality_produces_same_log_electric
#print axioms actual_native_equality_constant_mass_difference_differential
end
end EMClassification.Tod3.Recovery