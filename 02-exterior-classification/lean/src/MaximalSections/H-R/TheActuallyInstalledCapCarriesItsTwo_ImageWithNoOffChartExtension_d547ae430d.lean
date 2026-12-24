import C30RTod5TheSamePhysicalExtremeZeroClockAndItsTwoRealAngularMotionsGiveBothSharpCapDensityCancellationsAtEveryParameterR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "Gram" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)

def C30RTod5BothWrittenCapDensitiesCancelAt
    (Γ:Ω→ℝ)(γ:Ω→Gram)(Y W:Ω→Ω)(z:Ω):Prop :=
  let A:=c30rTod5WrittenSymmetricPlaneGram γ
  let d:=fun y=>Real.sqrt (A y).det
  0<Γ z ∧ 0<(A z).det ∧ DifferentiableAt ℝ Γ z ∧ DifferentiableAt ℝ d z ∧
    DifferentiableAt ℝ W z ∧ DifferentiableAt ℝ Y z ∧
    fderiv ℝ Γ z (W z)=0 ∧ fderiv ℝ Γ z (Y z)=0 ∧
    c30rTod5ActualPlaneVectorDivergence (fun y=>d y • W y) z=0 ∧
    c30rTod5ActualPlaneVectorDivergence (fun y=>d y • Y y) z=0

theorem c30rTod5_both_exact_written_cap_densities_are_invariant_under_the_same_four_local_angular_germs
    (Γ Γ₀:Ω→ℝ)(γ γ₀:Ω→Gram)(Y Y₀ W W₀:Ω→Ω)(z:Ω)
    (hΓ:Γ=ᶠ[𝓝 z]Γ₀)(hγ:γ=ᶠ[𝓝 z]γ₀)(hY:Y=ᶠ[𝓝 z]Y₀)(hW:W=ᶠ[𝓝 z]W₀)
    (base:C30RTod5BothWrittenCapDensitiesCancelAt Γ₀ γ₀ Y₀ W₀ z):
    C30RTod5BothWrittenCapDensitiesCancelAt Γ γ Y W z:=by
  let A:=c30rTod5WrittenSymmetricPlaneGram γ
  let A₀:=c30rTod5WrittenSymmetricPlaneGram γ₀
  let d:=fun y=>Real.sqrt (A y).det
  let d₀:=fun y=>Real.sqrt (A₀ y).det
  have hA:A=ᶠ[𝓝 z]A₀:=hγ.mono (fun y h=>by
    change c30rTod5WrittenSymmetricPlaneGram γ y=c30rTod5WrittenSymmetricPlaneGram γ₀ y
    unfold c30rTod5WrittenSymmetricPlaneGram
    rw [h])
  have hd:d=ᶠ[𝓝 z]d₀:=hA.mono (fun y h=>congrArg (fun A=>Real.sqrt A.det) h)
  have divY:c30rTod5ActualPlaneVectorDivergence (fun y=>d y • Y y) z=
      c30rTod5ActualPlaneVectorDivergence (fun y=>d₀ y • Y₀ y) z:=by
    have e:(fun y=>d y • Y y)=ᶠ[𝓝 z](fun y=>d₀ y • Y₀ y):=
      (hd.and hY).mono (fun _ h=>congrArg₂ (fun t (v:Ω)=>t • v) h.1 h.2)
    unfold c30rTod5ActualPlaneVectorDivergence
    rw [Filter.EventuallyEq.fderiv_eq e]
  have divW:c30rTod5ActualPlaneVectorDivergence (fun y=>d y • W y) z=
      c30rTod5ActualPlaneVectorDivergence (fun y=>d₀ y • W₀ y) z:=by
    have e:(fun y=>d y • W y)=ᶠ[𝓝 z](fun y=>d₀ y • W₀ y):=
      (hd.and hW).mono (fun _ h=>congrArg₂ (fun t (v:Ω)=>t • v) h.1 h.2)
    unfold c30rTod5ActualPlaneVectorDivergence
    rw [Filter.EventuallyEq.fderiv_eq e]
  obtain ⟨p,g,DΓ,Dd,DW,DY,CW,CY,Dw,Dy⟩:=base
  change 0<Γ z ∧ 0<(A z).det ∧ DifferentiableAt ℝ Γ z ∧ DifferentiableAt ℝ d z ∧
    DifferentiableAt ℝ W z ∧ DifferentiableAt ℝ Y z ∧
    fderiv ℝ Γ z (W z)=0 ∧ fderiv ℝ Γ z (Y z)=0 ∧
    c30rTod5ActualPlaneVectorDivergence (fun y=>d y • W y) z=0 ∧
    c30rTod5ActualPlaneVectorDivergence (fun y=>d y • Y y) z=0
  exact ⟨hΓ.self_of_nhds.symm ▸ p,hA.self_of_nhds.symm ▸ g,DΓ.congr_of_eventuallyEq hΓ,
    Dd.congr_of_eventuallyEq hd,DW.congr_of_eventuallyEq hW,DY.congr_of_eventuallyEq hY,
    by rw [hΓ.fderiv_eq,hW.self_of_nhds];exact CW,
    by rw [hΓ.fderiv_eq,hY.self_of_nhds];exact CY,divW.trans Dw,divY.trans Dy⟩

/-- The exact intrinsic two-flow result is read in the same true
angular domain used by an installed cap. The need for derivatives
does not extend the physical metric outside that domain. -/
theorem c30rTod5_the_same_written_cap_density_cancellations_hold_on_its_actual_receiving_angle_with_no_off_chart_agreement
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (Z:C30RTod5FixedNativePhysicalTerminalCapAngles C)(paid:C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation Z)
    (e:OpenPartialHomeomorph C Ω)(es:ContMDiffOn I₂ I₂ ∞ e e.source)(ei:ContMDiffOn I₂ I₂ ∞ e.symm e.target)
    (Γ:Ω→ℝ)(γ:Ω→Gram)(Y W:Ω→Ω)
    (all:∀z∈e.target,Γ z=Z.Γ (e.symm z)∧γ z=c30rTod5LiteralAngularGramWrittenIn Z.γ e z∧
      Y z=mfderiv I₂ I₂ e (e.symm z) (Z.Y (e.symm z))∧W z=mfderiv I₂ I₂ e (e.symm z) (Z.W (e.symm z))):
    ∀z∈e.target,C30RTod5BothWrittenCapDensitiesCancelAt Γ γ Y W z:=by
  intro z hz
  have h:∀ᶠ x in 𝓝 z,x∈e.target:=e.open_target.eventually_mem hz
  exact c30rTod5_both_exact_written_cap_densities_are_invariant_under_the_same_four_local_angular_germs
    Γ (Z.Γ∘e.symm) γ (c30rTod5LiteralAngularGramWrittenIn Z.γ e)
    Y (fun x=>mfderiv I₂ I₂ e (e.symm x) (Z.Y (e.symm x)))
    W (fun x=>mfderiv I₂ I₂ e (e.symm x) (Z.W (e.symm x))) z
    (h.mono (fun y hy=>(all y hy).1)) (h.mono (fun y hy=>(all y hy).2.1))
    (h.mono (fun y hy=>(all y hy).2.2.1)) (h.mono (fun y hy=>(all y hy).2.2.2))
    (paid e es ei z hz)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_written_cap_density_cancellations_hold_on_its_actual_receiving_angle_with_no_off_chart_agreement
