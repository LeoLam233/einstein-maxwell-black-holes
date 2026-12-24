import C30RTod5TheActualChargedTrialBookRetainsItsLiteralPhysicalScreenGramAndTheDualEquationOfItsOwnCurrentR2

namespace EMClassification.Tod4
open C30RSeatEnds WedgeEdge ClassificationInput Tod3.Recovery Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

/-- Directly reinterprets the exact two original stationary angular
tensor rows as equalities on the real tangent axes. -/
theorem c30rTod5_the_native_gaussian_motion_tensor_equalities_hold_for_the_same_intrinsic_screen_and_drift
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (P:Y→Y)(Ps:ContMDiff I₂ I₂ ∞ P)
    (cov:∀x:Y,
       let e:=chartAt Ω x
       let q:=chartAt Ω (P x)
       let σ:Ω→Ω:=q∘P∘e.symm
       let L:=fderiv ℝ σ (e x)
       let z:=chargedGaussianAngleInjection (e x)
       let w:=chargedGaussianAngleInjection (q (P x))
       (∀u:Ω,chargedPhysicalDrift (A x).A z u=chargedPhysicalDrift (A (P x)).A w (L u)) ∧
       ∀u v:Ω,chargedTrueScreenG (A x).A z u v=chargedTrueScreenG (A (P x)).A w (L u) (L v)):
    (∀x (u:TangentSpace I₂ x),c30rTod5ChargedIntrinsicScreenDrift A (P x) (mfderiv I₂ I₂ P x u)=
       c30rTod5ChargedIntrinsicScreenDrift A x u) ∧
    ∀x (u v:TangentSpace I₂ x),c30rTod5ChargedIntrinsicScreenGram A (P x) (mfderiv I₂ I₂ P x u) (mfderiv I₂ I₂ P x v)=
       c30rTod5ChargedIntrinsicScreenGram A x u v := by
  have exactD(x:Y)(v:TangentSpace I₂ x):
      let e:=chartAt Ω x
      let q:=chartAt Ω (P x)
      let σ:Ω→Ω:=q∘P∘e.symm
      fderiv ℝ σ (e x) (mfderiv I₂ I₂ e x v)=mfderiv I₂ I₂ q (P x) (mfderiv I₂ I₂ P x v) := by
    intro e q σ
    have xe:x∈e.source:=mem_chart_source _ _
    have xq:P x∈q.source:=mem_chart_source _ _
    have es:ContMDiffAt I₂ I₂ ∞ e x:=
      ((contMDiffOn_chart (I:=I₂) (n:=∞) (x:=x)).contMDiffAt (e.open_source.mem_nhds xe))
    have er:ContMDiffAt I₂ I₂ ∞ e.symm (e x):=
      ((contMDiffOn_chart_symm (I:=I₂) (n:=∞) (x:=x)).contMDiffAt (e.open_target.mem_nhds (e.map_source xe)))
    have qs:ContMDiffAt I₂ I₂ ∞ q (P x):=
      ((contMDiffOn_chart (I:=I₂) (n:=∞) (x:=P x)).contMDiffAt (q.open_source.mem_nhds xq))
    have rs:ContMDiffAt I₂ I₂ ∞ (P∘e.symm) (e x):=Ps.contMDiffAt.comp _ er
    have read:(P∘e.symm) (e x)=P x:=congrArg P (e.left_inv xe)
    have ss:ContMDiffAt I₂ I₂ ∞ σ (e x):= (read.symm ▸ qs).comp _ rs
    have near:σ∘e=ᶠ[𝓝 x]q∘P:=(e.open_source.eventually_mem xe).mono (fun y Y=>congrArg (fun z=>q (P z)) (e.left_inv Y))
    have dComp:=mfderiv_comp_apply x (ss.mdifferentiableAt (by simp)) (es.mdifferentiableAt (by simp)) v
    rw [near.mfderiv_eq (I:=I₂) (I':=I₂),mfderiv_eq_fderiv] at dComp
    exact dComp.symm.trans (mfderiv_comp_apply x (qs.mdifferentiableAt (by simp)) (Ps.mdifferentiableAt (by simp)) v)
  constructor
  · intro x u
    let e:=chartAt Ω x
    let q:=chartAt Ω (P x)
    let σ:Ω→Ω:=q∘P∘e.symm
    change chargedPhysicalDrift (A (P x)).A (chargedGaussianAngleInjection (q (P x)))
      (mfderiv I₂ I₂ q (P x) (mfderiv I₂ I₂ P x u))=
      chargedPhysicalDrift (A x).A (chargedGaussianAngleInjection (e x)) (mfderiv I₂ I₂ e x u)
    have d:fderiv ℝ σ (e x) (mfderiv I₂ I₂ e x u)=mfderiv I₂ I₂ q (P x) (mfderiv I₂ I₂ P x u):=exactD x u
    have h:=
      (cov x).1 (mfderiv I₂ I₂ e x u)
    change chargedPhysicalDrift (A x).A (chargedGaussianAngleInjection (e x)) (mfderiv I₂ I₂ e x u)=
      chargedPhysicalDrift (A (P x)).A (chargedGaussianAngleInjection (q (P x)))
        (fderiv ℝ σ (e x) (mfderiv I₂ I₂ e x u)) at h
    rw [d] at h
    exact h.symm
  · intro x u v
    let e:=chartAt Ω x
    let q:=chartAt Ω (P x)
    let σ:Ω→Ω:=q∘P∘e.symm
    rw [c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical,
      c30rTod5_the_two_original_charged_intrinsic_gram_spellings_are_identical,
      actualOriginalChargedTangentGram,actualOriginalChargedTangentGram,
      originalChargedAngularGram_apply,originalChargedAngularGram_apply]
    have du:fderiv ℝ σ (e x) (mfderiv I₂ I₂ e x u)=mfderiv I₂ I₂ q (P x) (mfderiv I₂ I₂ P x u):=exactD x u
    have dv:fderiv ℝ σ (e x) (mfderiv I₂ I₂ e x v)=mfderiv I₂ I₂ q (P x) (mfderiv I₂ I₂ P x v):=exactD x v
    have h:=
      (cov x).2 (mfderiv I₂ I₂ e x u) (mfderiv I₂ I₂ e x v)
    change chargedTrueScreenG (A x).A (chargedGaussianAngleInjection (e x)) (mfderiv I₂ I₂ e x u) (mfderiv I₂ I₂ e x v)=
      chargedTrueScreenG (A (P x)).A (chargedGaussianAngleInjection (q (P x)))
        (fderiv ℝ σ (e x) (mfderiv I₂ I₂ e x u)) (fderiv ℝ σ (e x) (mfderiv I₂ I₂ e x v)) at h
    rw [du,dv] at h
    exact h.symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_gaussian_motion_tensor_equalities_hold_for_the_same_intrinsic_screen_and_drift