import integration_tod3.SpinActualNativeNormalDiracJets
import integration_tod3.SpinActualNativeNormalPlaneCurvature
import integration_tod3.SpinActualPhysicalSpinCurvatureLift
import integration_tod3.SpinActualSmoothEnergyPairSymmetry

/-! L4838–4850: genuine Lichnerowicz identity of the actual native
spinor and its original h in a normal chart. The derivative used
in the local regularity proof is the same covariant derivative here,
and the scalar term is the original Gauss scalar. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_spin_cov_transport
    (h : SpatialCov2) (i : Ix3) (z : SpaceModel→Spin) (x : SpaceModel)
    (reg : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    actualWrittenSpinCov (actualPhysicalCubeSpinGamma h) i
      (fun y=>z (actualSpaceCubeCL.symm y)) (actualSpaceCubeCL x)=actualNativeSpinCov h i z x := by
  unfold actualWrittenSpinCov actualNativeSpinCov actualPhysicalCubeSpinGamma
  rw [actual_native_spin_partial_in_physical_cube z x i reg]
  simp only [actualSpaceCubeCL.symm_apply_apply]

theorem actual_native_spin_cov_twice_transport
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (reg : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) (i j : Ix3) (x : SpaceModel) :
    actualWrittenSpinCov (actualPhysicalCubeSpinGamma h) i
      (actualWrittenSpinCov (actualPhysicalCubeSpinGamma h) j (fun y=>z (actualSpaceCubeCL.symm y)))
      (actualSpaceCubeCL x)=actualNativeSpinCov h i (actualNativeSpinCov h j z) x := by
  have W : actualWrittenSpinCov (actualPhysicalCubeSpinGamma h) j (fun y=>z (actualSpaceCubeCL.symm y))=
      (fun y=>actualNativeSpinCov h j z (actualSpaceCubeCL.symm y)) := by
    funext y
    have E := actual_native_spin_cov_transport h j z (actualSpaceCubeCL.symm y)
      (fun a=>(reg a).differentiable (by simp) _)
    rwa [actualSpaceCubeCL.apply_symm_apply] at E
  rw [W]
  exact actual_native_spin_cov_transport h i (actualNativeSpinCov h j z) x
    (fun a=>(actual_native_spin_cov_smooth h H sym pos z reg j a).differentiable (by simp) x)

theorem actual_native_normal_spin_first_cov_eq_partial
    (h : SpatialCov2) (x : SpaceModel) (i : Ix3) (z : SpaceModel→Spin)
    (A : actualNativeSpinConnection h i x=0) :
    actualNativeSpinCov h i z x=actualNativeSpinPartial i z x := by
  have E : actualNativeSpinFrameGamma h x i=0 := by
    unfold actualNativeSpinFrameGamma
    rw [A]
    funext a
    fin_cases a <;> rfl
  simp [actualNativeSpinCov,E,writtenSpinConnection]

theorem actual_native_normal_spin_Hessian_commutator
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) (p : Fin 3) :
    actualNativeSpinHessianAt h z x (actualSpinPlane p).1 (actualSpinPlane p).2-
      actualNativeSpinHessianAt h z x (actualSpinPlane p).2 (actualSpinPlane p).1=
      writtenSpinConnection (actualNativePlaneCurv h x p) (z x) := by
  let i := (actualSpinPlane p).1
  let j := (actualSpinPlane p).2
  have Q (k : Ix3) := actual_native_normal_spin_frame_first_jet univ isOpen_univ h x
    (mem_univ x) (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) value normal k
  have A (k : Ix3) := (Q k).2.2.2.2
  have E := actual_physical_cube_spin_curvature_lift h H sym pos
    (fun y=>z (actualSpaceCubeCL.symm y)) (fun a=>(hz a).comp actualSpaceCubeCL.symm.contDiff) i j x
  rw [actual_native_spin_cov_twice_transport h H sym pos z hz,
    actual_native_spin_cov_twice_transport h H sym pos z hz,
    actual_native_normal_spin_first_cov_eq_partial h x i _ (A i),
    actual_native_normal_spin_first_cov_eq_partial h x j _ (A j),
    actualSpaceCubeCL.symm_apply_apply,(Q i).1,(Q i).2.1,Matrix.one_mul,Matrix.mul_one] at E
  have R : actualSpinSkewCoefficients (actualNativeOriginalRiemannMatrix h i j x)=
      actualNativePlaneCurv h x p := by
    funext a
    have B (k l : Ix3) := actual_native_spin_Gamma_Riemann_matrix_read univ isOpen_univ h x
      (mem_univ x) (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) i j k l
    fin_cases a
    · exact (B 0 1).symm
    · exact (B 0 2).symm
    · exact (B 1 2).symm
  rw [R] at E
  exact E

theorem actual_native_normal_Lichnerowicz
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) :
    actualNativeCovariantDirac h (actualNativeCovariantDirac h z) x=
      roughAt (actualNativeSpinHessianAt h z x)+
        ((Tod4.actualHorizontalIntrinsicScalar h x/4 : ℝ):ℂ) • z x := by
  let N := actualNativeSpinHessianAt h z x
  let R := actualNativePlaneCurv h x
  have H₂ (a b : Ix3) : ContDiffAt ℝ 2 (fun y=>h y a b) x :=
    ((H a b).of_le (by simp)).contDiffAt
  have inv (a b : Ix3) : DifferentiableAt ℝ (fun y=>((h y)⁻¹) a b) x :=
    (contDiffOn_univ.mp (actual_native_spin_inverse_h_smooth univ h
      (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) a b)).differentiable (by simp) x
  have S (p q : Fin 3) : R p q=R q p :=
    actual_native_normal_plane_curv_pair_symmetry h x value normal H₂ inv
      (Filter.Eventually.of_forall sym) p q
  have C (p : Fin 3) := actual_native_normal_spin_Hessian_commutator h H sym pos x value normal z hz p
  rw [actual_native_normal_Dirac_square_read h H sym pos x value normal z hz]
  change diracSquaredAt N=_
  rw [actual_spin_normal_frame_Lichnerowicz_pair_symmetric (z x) N R S (C 0) (C 1) (C 2)]
  have q := actual_native_normal_scalar_curvature_plane_trace h x value normal H sym pos
  congr 2
  apply congrArg Complex.ofReal
  rw [q]
  change -(R 0 0+R 1 1+R 2 2)/2= -2*(R 0 0+R 1 1+R 2 2)/4
  ring

#print axioms actual_native_spin_cov_twice_transport
#print axioms actual_native_normal_spin_Hessian_commutator
#print axioms actual_native_normal_Lichnerowicz
end
end EMClassification.Tod3.SpinClifford
