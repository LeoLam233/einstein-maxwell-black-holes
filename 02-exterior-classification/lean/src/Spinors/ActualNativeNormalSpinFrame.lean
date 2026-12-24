import integration_tod3.SpinActualNativeFrameCurvature

/-! In the genuine h-normal chart the same constructed dual frame
agrees with the coordinate frame to first order. This is obtained
from the exact differentiated Gram, not from a choice of test jets. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_spin_cholesky_at_identity :
    actualSpinCoframe (1:SpinRealMatrix)=1 ∧ actualSpinFrame (1:SpinRealMatrix)=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [actualSpinCoframe,actualSpinFrame,cholP,cholQ,cholR,cholS2,cholS,cholU,cholW2,cholW,
      Matrix.one_apply]

theorem actual_native_normal_spin_frame_first_jet
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (sym : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (value : h x=1)
    (normal : ∀ i a b,normCutSpatialPartial (fun y=>h y a b) x i=0) (i : Ix3) :
    actualSpinCoframe (h x)=1 ∧ actualSpinFrame (h x)=1 ∧
      actualNativeSpinPartialMatrix (fun y=>actualSpinCoframe (h y)) i x=0 ∧
      actualNativeSpinPartialMatrix (fun y=>actualSpinFrame (h y)) i x=0 ∧
      actualNativeSpinConnection h i x=0 := by
  let P := fun y=>actualSpinCoframe (h y)
  let F := fun y=>actualSpinFrame (h y)
  let D := actualNativeSpinPartialMatrix
  let dp := D P i x
  let df := D F i x
  have P1 : P x=1 := by unfold P; rw [value]; exact actual_spin_cholesky_at_identity.1
  have F1 : F x=1 := by unfold F; rw [value]; exact actual_spin_cholesky_at_identity.2
  have nb : ∀ᶠ y in 𝓝 x,y∈Ω := O.mem_nhds hx
  obtain ⟨Pr,Fr⟩ := actual_native_spin_frames_smooth Ω h H sym pos
  have pd (a b : Ix3) : DifferentiableAt ℝ (fun y=>P y a b) x :=
    ((Pr a b).contDiffAt nb).differentiableAt (by simp)
  have fd (a b : Ix3) : DifferentiableAt ℝ (fun y=>F y a b) x :=
    ((Fr a b).contDiffAt nb).differentiableAt (by simp)
  have met : ∀ᶠ y in 𝓝 x,(P y).transpose*P y=h y :=
    nb.mono (fun y hy=>(actual_spin_coframe_gram_positive (h y) (sym y hy) (pos y hy)).1)
  have dual : ∀ᶠ y in 𝓝 x,P y*F y=1 :=
    nb.mono (fun y hy=>(actual_spin_coframe_dual_exact (h y) (sym y hy) (pos y hy)).1)
  have dh : D h i x=0 := Matrix.ext fun a b=>normal i a b
  have skew : dp.transpose+dp=0 := by
    have T := actual_native_spin_PartialMatrix_germ met i
    have pst (a b : Ix3) : DifferentiableAt ℝ (fun y=>(P y).transpose a b) x := pd b a
    rw [actual_native_spin_PartialMatrix_mul (fun y=>(P y).transpose) P i x pst pd,
      actual_native_spin_PartialMatrix_transpose,P1,Matrix.transpose_one,Matrix.mul_one,Matrix.one_mul] at T
    change dp.transpose+dp=D h i x at T
    exact T.trans dh
  have f' : df= -dp := by
    have T := actual_native_spin_PartialMatrix_germ dual i
    rw [actual_native_spin_PartialMatrix_mul P F i x pd fd,P1,F1,Matrix.mul_one,Matrix.one_mul,
      actual_native_spin_PartialMatrix_const] at T
    change dp+df=0 at T
    calc
      df = dp+df-dp := by abel
      _ = -dp := by rw [T,zero_sub]
  have sd (a b : Ix3) : dp a b= -dp b a := by
    have S := congrArg (fun M : SpinRealMatrix=>M b a) skew
    change dp a b+dp b a=0 at S
    linarith only [S]
  have diag (a : Ix3) : dp a a=0 := by linarith only [sd a a]
  have zeroLow (a b : Ix3) (e : ∀ y : SpaceModel,P y a b=0) : dp a b=0 := by
    have z := funext e
    change normCutSpatialPartial (fun y=>P y a b) x i=0
    rw [z,normCutSpatialPartial,(hasFDerivAt_const (0:ℝ) x).fderiv]
    rfl
  have p10 : dp 1 0=0 := zeroLow 1 0 (fun _=>rfl)
  have p20 : dp 2 0=0 := zeroLow 2 0 (fun _=>rfl)
  have p21 : dp 2 1=0 := zeroLow 2 1 (fun _=>rfl)
  have eq : dp=0 := by
    ext a b
    fin_cases a <;> fin_cases b
    · exact diag 0
    · change dp 0 1=0; rw [sd 0 1,p10,neg_zero]
    · change dp 0 2=0; rw [sd 0 2,p20,neg_zero]
    · exact p10
    · exact diag 1
    · change dp 1 2=0; rw [sd 1 2,p21,neg_zero]
    · exact p20
    · exact p21
    · exact diag 2
  refine ⟨P1,F1,eq,by change df=0; rw [f',eq,neg_zero],?_⟩
  have Γ : actualNativeSpinGamma h i x=0 := by
    ext a b
    simp [actualNativeSpinGamma,norm_original_true_spatial_Christoffel_axes,normal]
  change actualSpinFrameConnectionMatrix (P x) (F x) (actualNativeSpinGamma h i x) dp=0
  rw [Γ,eq,actualSpinFrameConnectionMatrix,Matrix.mul_zero,sub_zero,Matrix.zero_mul]

#print axioms actual_spin_cholesky_at_identity
#print axioms actual_native_normal_spin_frame_first_jet
end
end EMClassification.Tod3.SpinClifford
