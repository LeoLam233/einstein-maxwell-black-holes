import C30RTod5BothRealCapDriftsPayTheirOwnAngularVolumeCancellationInEachSameSelectedReceivingChart
import C30RTod5TheOriginalHeterogeneousMaterialAngularFieldsGiveTheSameIntrinsicPhysicalCapModelInEveryExactTerminalRoomR2
import C30RTod5TheGenuineInstalledPureCapKeepsItsExactChosenPowerCurvaturesAndBothPositivePressuresOnTheOriginalSignedTerminalChartR4

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]

/-- This is purely a same-witness transport: the written Gamma,
screen and drifts are the actual installed rows, supplied by the
intrinsic fields in this very original angular chart. -/
theorem c30rTod5_the_two_intrinsic_cancellation_laws_pass_to_the_four_exact_installed_angular_rows
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (h:C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation X)
    (e:OpenPartialHomeomorph C Ω)
    (es:ContMDiffOn I₂ I₂ ∞ e e.source)(ei:ContMDiffOn I₂ I₂ ∞ e.symm e.target)
    (Γ:Ω→ℝ)(γ:Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y W:Ω→Ω)
    (z:Ω)(zt:z∈e.target)
    (eqΓ:Γ=ᶠ[𝓝 z] X.Γ∘e.symm)
    (eqγ:γ=ᶠ[𝓝 z] c30rTod5LiteralAngularGramWrittenIn X.γ e)
    (eqY:Y=ᶠ[𝓝 z] fun y=>mfderiv I₂ I₂ e (e.symm y) (X.Y (e.symm y)))
    (eqW:W=ᶠ[𝓝 z] fun y=>mfderiv I₂ I₂ e (e.symm y) (X.W (e.symm y))):
    let A:=c30rTod5WrittenSymmetricPlaneGram γ
    0<Γ z ∧ 0<(A z).det ∧ DifferentiableAt ℝ Γ z ∧
      DifferentiableAt ℝ (fun y=>Real.sqrt (A y).det) z ∧
      DifferentiableAt ℝ W z ∧ DifferentiableAt ℝ Y z ∧
      fderiv ℝ Γ z (W z)=0 ∧ fderiv ℝ Γ z (Y z)=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (A y).det • W y) z=0 ∧
      c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (A y).det • Y y) z=0:=by
  intro A
  let Γ₀:=X.Γ∘e.symm
  let γ₀:=c30rTod5LiteralAngularGramWrittenIn X.γ e
  let Y₀(y:Ω):Ω:=mfderiv I₂ I₂ e (e.symm y) (X.Y (e.symm y))
  let W₀(y:Ω):Ω:=mfderiv I₂ I₂ e (e.symm y) (X.W (e.symm y))
  let A₀:=c30rTod5WrittenSymmetricPlaneGram γ₀
  have seq:A=ᶠ[𝓝 z] A₀:=eqγ.mono (fun y h=>by
    change c30rTod5WrittenSymmetricPlaneGram γ y=c30rTod5WrittenSymmetricPlaneGram γ₀ y
    change γ y=γ₀ y at h
    change c30rTod5WrittenSymmetricPlaneGram (fun _=>γ y) y=
      c30rTod5WrittenSymmetricPlaneGram (fun _=>γ₀ y) y
    rw [h])
  have deq:(fun y=>Real.sqrt (A y).det)=ᶠ[𝓝 z](fun y=>Real.sqrt (A₀ y).det):=
    seq.mono (fun _ H=>congrArg (fun a:Matrix (Fin 2) (Fin 2) ℝ=>Real.sqrt a.det) H)
  have wf:(fun y=>Real.sqrt (A y).det • W y)=ᶠ[𝓝 z](fun y=>Real.sqrt (A₀ y).det • W₀ y):=
    (deq.and eqW).mono (fun _ H=>congrArg₂ (fun (r:ℝ)(v:Ω)=>r • v) H.1 H.2)
  have yf:(fun y=>Real.sqrt (A y).det • Y y)=ᶠ[𝓝 z](fun y=>Real.sqrt (A₀ y).det • Y₀ y):=
    (deq.and eqY).mono (fun _ H=>congrArg₂ (fun (r:ℝ)(v:Ω)=>r • v) H.1 H.2)
  obtain ⟨p,d,L,m,w,y,gW,gY,vW,vY⟩:=h e es ei z zt
  refine ⟨eqΓ.eq_of_nhds.symm ▸ p,seq.eq_of_nhds.symm ▸ d,
    L.congr_of_eventuallyEq eqΓ,m.congr_of_eventuallyEq deq,
    w.congr_of_eventuallyEq eqW,y.congr_of_eventuallyEq eqY,?_,?_,?_,?_⟩
  · rw [eqΓ.fderiv_eq,eqW.eq_of_nhds]
    exact gW
  · rw [eqΓ.fderiv_eq,eqY.eq_of_nhds]
    exact gY
  · unfold c30rTod5ActualPlaneVectorDivergence
    rw [wf.fderiv_eq]
    exact vW
  · unfold c30rTod5ActualPlaneVectorDivergence
    rw [yf.fderiv_eq]
    exact vY

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_intrinsic_cancellation_laws_pass_to_the_four_exact_installed_angular_rows
