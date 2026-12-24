import integration_tod3.SpinActualNativeGammaSmooth
import integration_tod3.SpinActualFrameGaugeCurvature

/-! C30R L4838–48. The smooth genuine native metric produces the
curvature frame conjugation from actual derivatives of both frames.
The same native connection is used on both sides. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_spin_PartialMatrix_sub
    (P Q : SpaceModel→SpinRealMatrix) (i : Ix3) (x : SpaceModel)
    (hp : ∀ a b,DifferentiableAt ℝ (fun y=>P y a b) x)
    (hq : ∀ a b,DifferentiableAt ℝ (fun y=>Q y a b) x) :
    actualNativeSpinPartialMatrix (fun y=>P y-Q y) i x=
      actualNativeSpinPartialMatrix P i x-actualNativeSpinPartialMatrix Q i x := by
  ext a b
  change fderiv ℝ (fun y=>P y a b-Q y a b) x (endUnitAxis i)=_
  have E := ((hp a b).hasFDerivAt.sub (hq a b).hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>P y a b-Q y a b) x=
    fderiv ℝ (fun y=>P y a b) x-fderiv ℝ (fun y=>Q y a b) x at E
  rw [E]
  rfl

theorem actual_native_spin_matrix_mixed (P : SpaceModel→SpinRealMatrix) (x : SpaceModel)
    (h : ∀ a b,ContDiffAt ℝ 2 (fun y=>P y a b) x) (i j : Ix3) :
    actualNativeSpinPartialMatrix (actualNativeSpinPartialMatrix P j) i x=
      actualNativeSpinPartialMatrix (actualNativeSpinPartialMatrix P i) j x := by
  ext a b
  let f : SpaceModel→ℝ := fun y=>P y a b
  let L := fderiv ℝ (fderiv ℝ f) x
  have C := ((h a b).fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have R (s t : Ix3) : actualNativeSpinPartialMatrix (actualNativeSpinPartialMatrix P t) s x a b =
      L (endUnitAxis s) (endUnitAxis t) := by
    let K : (SpaceModel→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (endUnitAxis t)
    have D := K.hasFDerivAt.comp x C.hasFDerivAt
    change HasFDerivAt (fun y=>K (fderiv ℝ f y)) _ x at D
    change fderiv ℝ (fun y=>K (fderiv ℝ f y)) x (endUnitAxis s)=_
    rw [D.fderiv]
    rfl
  rw [R,R]
  exact ((h a b).isSymmSndFDerivAt (by simp)) _ _

def actualNativeSpinMatrixCurvature (A : Ix3→SpaceModel→SpinRealMatrix)
    (i j : Ix3) (x : SpaceModel) : SpinRealMatrix :=
  actualNativeSpinPartialMatrix (A j) i x-actualNativeSpinPartialMatrix (A i) j x+
    (A i x*A j x-A j x*A i x)

theorem actual_native_spin_frameCurvature_conjugates
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (sym : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (i j : Ix3) (x : SpaceModel) (hx : x∈Ω) :
    actualNativeSpinMatrixCurvature (actualNativeSpinConnection h) i j x=
      actualSpinCoframe (h x)*actualNativeSpinMatrixCurvature (actualNativeSpinGamma h) i j x*
        actualSpinFrame (h x) := by
  let P := fun y=>actualSpinCoframe (h y)
  let F := fun y=>actualSpinFrame (h y)
  let Γ := actualNativeSpinGamma h
  let A := actualNativeSpinConnection h
  let D := actualNativeSpinPartialMatrix
  have nb : ∀ᶠ y in 𝓝 x,y∈Ω := O.mem_nhds hx
  obtain ⟨Pr,Fr⟩ := actual_native_spin_frames_smooth Ω h H sym pos
  have pp (a b : Ix3) : ContDiffAt ℝ ∞ (fun y=>P y a b) x := (Pr a b).contDiffAt nb
  have pd (a b : Ix3) := (pp a b).differentiableAt (by simp)
  have fd (a b : Ix3) : DifferentiableAt ℝ (fun y=>F y a b) x :=
    ((Fr a b).contDiffAt nb).differentiableAt (by simp)
  have cd (k a b : Ix3) : DifferentiableAt ℝ (fun y=>Γ k y a b) x :=
    ((actual_native_spin_Gamma_smooth Ω O h H sym pos k a b).contDiffAt nb).differentiableAt (by simp)
  have pder (k a b : Ix3) : DifferentiableAt ℝ (fun y=>D P k y a b) x :=
    ((actual_native_spin_PartialMatrix_smooth Ω O P Pr k a b).contDiffAt nb).differentiableAt (by simp)
  have inv : F x*P x=1 := (actual_spin_coframe_dual_exact (h x) (sym x hx) (pos x hx)).2
  have dual : ∀ᶠ y in 𝓝 x,P y*F y=1 :=
    nb.mono (fun y hy=>(actual_spin_coframe_dual_exact (h y) (sym y hy) (pos y hy)).1)
  have dinv (k : Ix3) : D F k x= -(F x*D P k x*F x) := by
    have u := actual_native_spin_PartialMatrix_germ dual k
    rw [actual_native_spin_PartialMatrix_mul _ _ _ _ pd fd,actual_native_spin_PartialMatrix_const] at u
    exact actual_spin_dual_frame_derivative (P x) (F x) (D P k x) (D F k x) inv u
  have aid (k : Ix3) : A k x=(P x*Γ k x-D P k x)*F x := rfl
  have ad (k l : Ix3) :
      D (A l) k x=(D P k x*Γ l x+P x*D (Γ l) k x-D (D P l) k x)*F x+
        (P x*Γ l x-D P l x)*D F k x := by
    have gc (a b : Ix3) : DifferentiableAt ℝ (fun y=>(P y*Γ l y) a b) x := by
      simp only [Matrix.mul_apply]
      have H₀ (r : Ix3) : DifferentiableAt ℝ (fun y=>P y a r*Γ l y r b) x :=
        (pd a r).mul (cd l r b)
      exact DifferentiableAt.fun_sum (fun r _=>H₀ r)
    have dc (a b : Ix3) : DifferentiableAt ℝ (fun y=>(P y*Γ l y-D P l y) a b) x :=
      (gc a b).sub (pder l a b)
    change actualNativeSpinPartialMatrix (fun y=>(P y*Γ l y-D P l y)*F y) k x=_
    rw [actual_native_spin_PartialMatrix_mul _ _ _ _ dc fd,
      actual_native_spin_PartialMatrix_sub (fun y=>P y*Γ l y) (D P l) _ _ gc (pder l),
      actual_native_spin_PartialMatrix_mul _ _ _ _ pd (cd l)]
  have mixed := actual_native_spin_matrix_mixed P x (fun a b=>(pp a b).of_le (by simp)) i j
  change D (A j) i x-D (A i) j x+(A i x*A j x-A j x*A i x)=
    P x*(D (Γ j) i x-D (Γ i) j x+(Γ i x*Γ j x-Γ j x*Γ i x))*F x
  rw [ad i j,ad j i,aid i,aid j]
  have result := actual_spin_frame_curvature_gauge (P x) (F x) (Γ i x) (Γ j x) (D P i x) (D P j x)
    (D F i x) (D F j x) (D (Γ j) i x) (D (Γ i) j x) (D (D P j) i x) (D (D P i) j x)
    inv mixed (dinv i) (dinv j)
  rw [result,show D (Γ j) i x-D (Γ i) j x+Γ i x*Γ j x-Γ j x*Γ i x=
    D (Γ j) i x-D (Γ i) j x+(Γ i x*Γ j x-Γ j x*Γ i x) by abel]

#print axioms actual_native_spin_matrix_mixed
#print axioms actual_native_spin_frameCurvature_conjugates
end
end EMClassification.Tod3.SpinClifford
