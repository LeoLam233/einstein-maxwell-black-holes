import integration_tod3.SpinActualNativeSpinCurrent

/-! The Laplacian term in the spin-energy identity is the actual
intrinsic divergence of the h-gradient of the norm of this spinor.
At a normal-chart centre the inverse metric's first derivative
vanishes by differentiating the true inverse product. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSpinGradU (h : SpatialCov2) (z : SpaceModel→Spin) (y : SpaceModel) : Tangent :=
  ((h y)⁻¹).mulVec (fun i=>normCutSpatialPartial (fun t=>sqSpin (z t)) y i)

theorem actual_native_spin_inverse_normal_first_jet
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0) (i : Ix3) :
    ((h x)⁻¹ = (1:SpinRealMatrix)) ∧
      actualNativeSpinPartialMatrix (fun y=>(h y)⁻¹) i x=0 := by
  let V := fun y=>(h y)⁻¹
  have dV (a b : Ix3) : DifferentiableAt ℝ (fun y=>V y a b) x :=
    (contDiffOn_univ.mp (actual_native_spin_inverse_h_smooth univ h
      (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) a b)).differentiable (by simp) x
  have I : h x*V x=1 := Matrix.mul_nonsing_inv _ (actual_native_spin_h_det_unit _ (sym x) (pos x))
  rw [value,Matrix.one_mul] at I
  have EQ : (fun y=>h y*V y)=ᶠ[𝓝 x] (fun _=> (1:SpinRealMatrix)) := Filter.Eventually.of_forall
    (fun y=>Matrix.mul_nonsing_inv _ (actual_native_spin_h_det_unit _ (sym y) (pos y)))
  have E := actual_native_spin_PartialMatrix_germ EQ i
  rw [actual_native_spin_PartialMatrix_mul h V i x (fun a b=>(H a b).differentiable (by simp) x) dV,
    actual_native_spin_PartialMatrix_const,value,I,Matrix.one_mul,Matrix.mul_one] at E
  have h0 : actualNativeSpinPartialMatrix h i x=0 := Matrix.ext fun a b=>normal i a b
  rw [h0,zero_add] at E
  exact ⟨I,E⟩

theorem actual_native_spin_gradU_smooth
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) (i : Ix3) :
    ContDiff ℝ ∞ (fun y=>actualNativeSpinGradU h z y i) := by
  have U : ContDiff ℝ ∞ (fun y=>sqSpin (z y)) := contDiffOn_univ.mp
    (actual_native_hRe_components_smooth univ z z (fun a=>(hz a).contDiffOn) (fun a=>(hz a).contDiffOn))
  have dU (j : Ix3) : ContDiff ℝ ∞ (fun y=>normCutSpatialPartial (fun t=>sqSpin (z t)) y j) :=
    (U.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have V (a b : Ix3) : ContDiff ℝ ∞ (fun y=>((h y)⁻¹) a b) :=
    contDiffOn_univ.mp (actual_native_spin_inverse_h_smooth univ h
      (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) a b)
  simp only [actualNativeSpinGradU,Matrix.mulVec,dotProduct]
  exact ContDiff.sum (fun j _=>(V i j).mul (dU j))

theorem actual_native_spin_gradU_at_normal (h : SpatialCov2) (z : SpaceModel→Spin)
    (x : SpaceModel) (inv : (h x)⁻¹=(1:SpinRealMatrix))
    (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x) :
    actualNativeSpinGradU h z x=normJet (z x) (fun i=>actualNativeSpinPartial i z x) := by
  unfold actualNativeSpinGradU
  rw [inv,Matrix.one_mulVec]
  funext i
  exact actual_native_spin_norm_partial z x i hz

theorem actual_native_spin_gradU_divergence_normal
    (h : SpatialCov2) (H : ∀ a b,ContDiff ℝ ∞ (fun y=>h y a b))
    (sym : ∀ y a b,h y a b=h y b a)
    (pos : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiff ℝ ∞ (fun y=>z y a)) :
    actualHorizontalIntrinsicDivergence h (actualNativeSpinGradU h z) x=
      lapNormAt (z x) (fun i=>actualNativeSpinPartial i z x) (actualNativeSpinHessianAt h z x) := by
  let V := fun y=>(h y)⁻¹
  let Q := fun j y=>normCutSpatialPartial (fun t=>sqSpin (z t)) y j
  have I (i : Ix3) := actual_native_spin_inverse_normal_first_jet h H sym pos x value normal i
  have Vd (a b : Ix3) : DifferentiableAt ℝ (fun y=>V y a b) x :=
    (contDiffOn_univ.mp (actual_native_spin_inverse_h_smooth univ h
      (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) a b)).differentiable (by simp) x
  have U : ContDiff ℝ ∞ (fun y=>sqSpin (z y)) := contDiffOn_univ.mp
    (actual_native_hRe_components_smooth univ z z (fun a=>(hz a).contDiffOn) (fun a=>(hz a).contDiffOn))
  have Qd (j : Ix3) : DifferentiableAt ℝ (Q j) x :=
    ((U.fderiv_right (m:=∞) (by simp)).clm_apply (g:=fun _=>endUnitAxis j)
      contDiff_const).differentiable (by simp) x
  have V0 (i j : Ix3) : normCutSpatialPartial (fun y=>V y i j) x i=0 :=
    congrArg (fun M : SpinRealMatrix=>M i j) (I i).2
  have P (i j : Ix3) : normCutSpatialPartial (fun y=>V y i j*Q j y) x i=
      V x i j*normCutSpatialPartial (Q j) x i := by
    rw [actual_native_spin_scalar_axis_mul _ _ x i (Vd i j) (Qd j),V0 i j,zero_mul,zero_add]
  have G (i : Ix3) : normCutSpatialPartial (fun y=>actualNativeSpinGradU h z y i) x i=
      normCutSpatialPartial (Q i) x i := by
    let B (j : Ix3) (y : SpaceModel) := V y i j*Q j y
    have E : (fun y=>actualNativeSpinGradU h z y i)=(fun y=>∑ j : Ix3,B j y) := rfl
    have Bd (j : Ix3) : DifferentiableAt ℝ (B j) x := (Vd i j).mul (Qd j)
    have FD : fderiv ℝ (fun y=>∑ j : Ix3,B j y) x=∑ j : Ix3,fderiv ℝ (B j) x :=
      fderiv_fun_sum (fun j _=>Bd j)
    rw [E,normCutSpatialPartial,FD,_root_.sum_apply]
    change (∑ j,normCutSpatialPartial (fun y=>V y i j*Q j y) x i)=_
    simp only [P]
    change (V x).mulVec (fun j=>normCutSpatialPartial (Q j) x i) i=_
    rw [show V x=1 from (I i).1,Matrix.one_mulVec]
  have A (i : Ix3) := (actual_native_normal_spin_frame_first_jet univ isOpen_univ h x
    (mem_univ x) (fun a b=>(H a b).contDiffOn) (fun y _=>sym y) (fun y _=>pos y) value normal i).2.2.2.2
  have M (i : Ix3) : Q i=(fun y=>2*hRe (actualNativeSpinCov h i z y) (z y)) :=
    funext (fun y=>actual_native_spin_cov_norm_trace h z y (fun a=>(hz a).differentiable (by simp) y) i)
  have K (i : Ix3) : normCutSpatialPartial (Q i) x i=
      2*hRe (actualNativeSpinHessianAt h z x i i) (z x)+2*sqSpin (actualNativeSpinPartial i z x) := by
    let q := actualNativeSpinCov h i z
    have qd (a : Fin 2) := (actual_native_spin_cov_smooth h H sym pos z hz i a).differentiable (by simp) x
    have D := fun a=>(hz a).differentiable (by simp) x
    rw [M i,actual_native_spin_scalar_axis_mul _ _ x i
      ((hasFDerivAt_const (𝕜:=ℝ) (2:ℝ) x).differentiableAt)
      (actual_native_spin_hRe_differentiable q z x qd D)]
    have dc : normCutSpatialPartial (fun _ : SpaceModel=>(2:ℝ)) x i=0 := by
      rw [normCutSpatialPartial,(hasFDerivAt_const (𝕜:=ℝ) (2:ℝ) x).fderiv]
      rfl
    rw [dc,zero_mul,zero_add,actual_native_spin_hRe_partial q z x i qd D]
    change 2*(hRe (actualNativeSpinHessianAt h z x i i) (z x)+
      hRe (actualNativeSpinCov h i z x) (actualNativeSpinPartial i z x))=_
    have Z : actualNativeSpinCov h i z x=actualNativeSpinPartial i z x := by
      unfold actualNativeSpinCov actualNativeSpinFrameGamma
      rw [A i]
      have p : actualSpinSkewCoefficients (0:SpinRealMatrix)=0 := by
        funext a
        fin_cases a <;> rfl
      simp [p,writtenSpinConnection]
    rw [Z,mul_add]
    rfl
  rw [actual_native_spin_intrinsic_divergence_normal_axes h x _ normal]
  simp only [G,K,lapNormAt]

#print axioms actual_native_spin_inverse_normal_first_jet
#print axioms actual_native_spin_gradU_at_normal
#print axioms actual_native_spin_gradU_divergence_normal
end
end EMClassification.Tod3.SpinClifford
