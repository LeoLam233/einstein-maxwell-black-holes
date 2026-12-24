import integration_tod3.SpinActualNativeMetricCompatibility
import integration_tod3.SpinActualSmoothSpinFrame
import integration_tod3.SpinActualFrameConnectionSkew

/-! Produce the actual orthonormal spin connection from the original
induced spatial metric and its native Levi-Civita connection.
Both differentiated coframe relations are germ identities of
these very matrices. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function SpinCompactness
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeSpinPartialMatrix (P : SpaceModel→SpinRealMatrix)
    (i : Ix3) (x : SpaceModel) : SpinRealMatrix :=
  fun a b=>normCutSpatialPartial (fun y=>P y a b) x i

theorem actual_native_spin_PartialMatrix_transpose
    (P : SpaceModel→SpinRealMatrix) (i : Ix3) (x : SpaceModel) :
    actualNativeSpinPartialMatrix (fun y=>(P y).transpose) i x=
      (actualNativeSpinPartialMatrix P i x).transpose := rfl

theorem actual_native_spin_PartialMatrix_mul
    (P Q : SpaceModel→SpinRealMatrix) (i : Ix3) (x : SpaceModel)
    (hp : ∀ a b,DifferentiableAt ℝ (fun y=>P y a b) x)
    (hq : ∀ a b,DifferentiableAt ℝ (fun y=>Q y a b) x) :
    actualNativeSpinPartialMatrix (fun y=>P y*Q y) i x=
      actualNativeSpinPartialMatrix P i x*Q x+P x*actualNativeSpinPartialMatrix Q i x := by
  ext a b
  change fderiv ℝ (fun y=>∑ k,P y a k*Q y k b) x (endUnitAxis i)=
    (∑ k,normCutSpatialPartial (fun y=>P y a k) x i*Q x k b)+
      ∑ k,P x a k*normCutSpatialPartial (fun y=>Q y k b) x i
  have d (k : Ix3) : DifferentiableAt ℝ (fun y=>P y a k*Q y k b) x :=
    (hp a k).mul (hq k b)
  rw [fderiv_fun_sum (fun k _=>d k),sum_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have D := ((hp a k).hasFDerivAt.mul (hq k b).hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>P y a k*Q y k b) x=
    P x a k • fderiv ℝ (fun y=>Q y k b) x+Q x k b • fderiv ℝ (fun y=>P y a k) x at D
  rw [D]
  simp only [normCutSpatialPartial,add_apply,smul_apply,smul_eq_mul]
  ring

theorem actual_native_spin_PartialMatrix_germ
    {P Q : SpaceModel→SpinRealMatrix} {x : SpaceModel}
    (g : P=ᶠ[𝓝 x] Q) (i : Ix3) :
    actualNativeSpinPartialMatrix P i x=actualNativeSpinPartialMatrix Q i x := by
  ext a b
  have z : (fun y=>P y a b)=ᶠ[𝓝 x] fun y=>Q y a b :=
    g.mono (fun y hy=>congrFun (congrFun hy a) b)
  exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) z.fderiv_eq

theorem actual_native_spin_PartialMatrix_const
    (P : SpinRealMatrix) (i : Ix3) (x : SpaceModel) :
    actualNativeSpinPartialMatrix (fun _=>P) i x=0 := by
  ext a b
  unfold actualNativeSpinPartialMatrix normCutSpatialPartial
  rw [(hasFDerivAt_const (P a b) x).fderiv]
  rfl

theorem actual_native_spin_frames_smooth
    (Ω : Set SpaceModel) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) Ω)
    (sym : ∀ x∈Ω,∀ i j,h x i j=h x j i)
    (hp : ∀ x∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) :
    (∀ a b,ContDiffOn ℝ ∞ (fun x=>actualSpinCoframe (h x) a b) Ω) ∧
      (∀ a b,ContDiffOn ℝ ∞ (fun x=>actualSpinFrame (h x) a b) Ω) := by
  let L := actualSpaceCubeCL
  let Ω' := L.symm ⁻¹' Ω
  let g : CubePoint→SpinRealMatrix := fun y=>h (L.symm y)
  have hs (i j : Fin 3) : ContDiffOn ℝ ∞ (fun y=>g y i j) Ω' :=
    (H i j).comp L.symm.contDiff.contDiffOn (fun _ hy=>hy)
  obtain ⟨P,F⟩ := actual_spin_frame_smooth_on Ω' g hs (fun y hy=>sym (L.symm y) hy)
    (fun y hy=>hp (L.symm y) hy)
  have m : MapsTo L Ω Ω' := fun y hy=>by
    change L.symm (L y)∈Ω
    rwa [L.symm_apply_apply]
  have Lc : ContDiffOn ℝ ∞ (fun x : SpaceModel=>L x) Ω := L.contDiff.contDiffOn
  constructor
  · intro a b
    have Z := (P a b).comp Lc m
    change ContDiffOn ℝ ∞ (fun y=>actualSpinCoframe (h (L.symm (L y))) a b) Ω at Z
    simpa only [L.symm_apply_apply] using Z
  · intro a b
    have Z := (F a b).comp Lc m
    change ContDiffOn ℝ ∞ (fun y=>actualSpinFrame (h (L.symm (L y))) a b) Ω at Z
    simpa only [L.symm_apply_apply] using Z

def actualNativeSpinConnection (h : SpatialCov2) (i : Ix3) (x : SpaceModel) : SpinRealMatrix :=
  actualSpinFrameConnectionMatrix (actualSpinCoframe (h x)) (actualSpinFrame (h x))
    (actualNativeSpinGamma h i x)
    (actualNativeSpinPartialMatrix (fun y=>actualSpinCoframe (h y)) i x)

theorem actual_native_same_h_produces_spin_connection
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (hp : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) (i : Ix3) :
    (actualNativeSpinConnection h i x).transpose+actualNativeSpinConnection h i x=0 ∧
      actualNativeSpinConnection h i x=(actualSpinCoframe (h x))*
        (actualNativeSpinPartialMatrix (fun y=>actualSpinFrame (h y)) i x+
          actualNativeSpinGamma h i x*actualSpinFrame (h x)) := by
  let P := fun y=>actualSpinCoframe (h y)
  let F := fun y=>actualSpinFrame (h y)
  let G := actualNativeSpinGamma h i x
  let dp := actualNativeSpinPartialMatrix P i x
  let df := actualNativeSpinPartialMatrix F i x
  let dh := actualNativeSpinMetricPartial h i x
  have nb : ∀ᶠ y in 𝓝 x,y∈Ω := O.mem_nhds hx
  obtain ⟨Pr,Fr⟩ := actual_native_spin_frames_smooth Ω h H sym hp
  have pd (a b : Ix3) : DifferentiableAt ℝ (fun y=>P y a b) x :=
    ((Pr a b).contDiffAt nb).differentiableAt (by simp)
  have fd (a b : Ix3) : DifferentiableAt ℝ (fun y=>F y a b) x :=
    ((Fr a b).contDiffAt nb).differentiableAt (by simp)
  have met : ∀ᶠ y in 𝓝 x,(P y).transpose*P y=h y :=
    nb.mono (fun y hy=>(actual_spin_coframe_gram_positive (h y) (sym y hy) (hp y hy)).1)
  have dual : ∀ᶠ y in 𝓝 x,P y*F y=1 :=
    nb.mono (fun y hy=>(actual_spin_coframe_dual_exact (h y) (sym y hy) (hp y hy)).1)
  have hs : ∀ᶠ y in 𝓝 x,(h y).transpose=h y :=
    nb.mono (fun y hy=>Matrix.ext fun a b=>sym y hy b a)
  have dmet : dp.transpose*P x+(P x).transpose*dp=dh := by
    have t := actual_native_spin_PartialMatrix_germ met i
    have pdT (a b : Ix3) : DifferentiableAt ℝ (fun y=>(P y).transpose a b) x := pd b a
    rw [actual_native_spin_PartialMatrix_mul (fun y=>(P y).transpose) P i x pdT pd,
      actual_native_spin_PartialMatrix_transpose] at t
    exact t
  have ddual : dp*F x+P x*df=0 := by
    have t := actual_native_spin_PartialMatrix_germ dual i
    rw [actual_native_spin_PartialMatrix_mul _ _ _ _ pd fd,actual_native_spin_PartialMatrix_const] at t
    exact t
  have detP := (actual_spin_coframe_gram_positive (h x) (sym x hx) (hp x hx)).2
  have hg : IsUnit (h x).det := by
    rw [←met.self_of_nhds,Matrix.det_mul,Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero detP.ne' detP.ne')
  have cmp : G.transpose*h x+h x*G=dh := (actual_native_spin_metric_compatible h i x hg hs).symm
  exact ⟨actual_frame_connection_skew_from_metric (P x) (F x) G dp (h x) dh
    met.self_of_nhds dual.self_of_nhds dmet cmp,
    actual_frame_connection_reads_derivative_frame (P x) (F x) G dp df ddual⟩

#print axioms actual_native_spin_PartialMatrix_mul
#print axioms actual_native_spin_frames_smooth
#print axioms actual_native_same_h_produces_spin_connection
end
end EMClassification.Tod3.SpinClifford
