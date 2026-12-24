import C30RTod5EachGenuineIntrinsicCapIsometrySuppliesTheSamePhysicalLapseAndDensitizedAngularFluxInAnyOfItsActualReceivingAnglesR3

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]

/-- All angular facts required by the genuine power barrier in a
reception of this fixed intrinsic physical cap. Both drifts are its
already selected fields, not independently chosen velocities. -/
def C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C):Prop :=
  ∀(e:OpenPartialHomeomorph C Ω),
    ContMDiffOn I₂ I₂ ∞ e e.source→ContMDiffOn I₂ I₂ ∞ e.symm e.target→
    ∀z∈e.target,
      let Γ:=X.Γ∘e.symm
      let γ:=c30rTod5LiteralAngularGramWrittenIn X.γ e
      let Y(y:Ω):Ω:=mfderiv I₂ I₂ e (e.symm y) (X.Y (e.symm y))
      let W(y:Ω):Ω:=mfderiv I₂ I₂ e (e.symm y) (X.W (e.symm y))
      0<Γ z ∧ 0<(c30rTod5WrittenSymmetricPlaneGram γ z).det ∧ DifferentiableAt ℝ Γ z ∧
      DifferentiableAt ℝ (fun y=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ y).det) z ∧
      DifferentiableAt ℝ W z ∧ DifferentiableAt ℝ Y z ∧
      fderiv ℝ Γ z (W z)=0 ∧ fderiv ℝ Γ z (Y z)=0 ∧
      c30rTod5ActualPlaneVectorDivergence
        (fun y=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ y).det • W y) z=0 ∧
      c30rTod5ActualPlaneVectorDivergence
        (fun y=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram γ y).det • Y y) z=0

theorem c30rTod5_the_two_actual_intrinsic_shape_isometries_of_one_cap_pay_both_physical_angular_divergences
    [IsManifold I₂ ∞ C]
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)(P Q:StationaryFlow C)(a b:ℝ)
    (PS:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
    (QS:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>Q.eval z.1 z.2))
    (Y:∀y,X.Y y=a • mfderiv RModel I₂ (fun t:ℝ=>P.eval t y) 0 (1:ℝ))
    (W:∀y,X.W y=b • mfderiv RModel I₂ (fun t:ℝ=>Q.eval t y) 0 (1:ℝ))
    (pKeep:C30RTod5CapActionPreservesItsLiteralShape X P)
    (qKeep:C30RTod5CapActionPreservesItsLiteralShape X Q):
    C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation X:=by
  intro e es ei z zt Γ γ V R
  obtain ⟨p,d,g,ρ,v,vg,vs⟩:=
    c30rTod5_a_true_cap_isometry_gives_its_lapse_and_densitized_flux_laws_in_the_identical_angular_reception
      X P a PS pKeep e es ei z zt
  obtain ⟨_,_,_,_,w,wg,ws⟩:=
    c30rTod5_a_true_cap_isometry_gives_its_lapse_and_densitized_flux_laws_in_the_identical_angular_reception
      X Q b QS qKeep e es ei z zt
  simp only [←Y] at v vg vs
  simp only [←W] at w wg ws
  exact ⟨p,d,g,ρ,w,v,wg,vg,ws,vs⟩

theorem c30rTod5_the_actual_one_action_of_a_positive_gravity_cap_also_pays_the_exact_vanishing_second_flux
    [IsManifold I₂ ∞ C]
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)(P:StationaryFlow C)(a:ℝ)
    (PS:ContMDiff (RModel.prod I₂) I₂ ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
    (Y:∀y,X.Y y=a • mfderiv RModel I₂ (fun t:ℝ=>P.eval t y) 0 (1:ℝ))
    (W:∀y,X.W y=0)(keep:C30RTod5CapActionPreservesItsLiteralShape X P):
    C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation X:=
  c30rTod5_the_two_actual_intrinsic_shape_isometries_of_one_cap_pay_both_physical_angular_divergences
    X P P a 0 PS PS Y (fun y=>(W y).trans (zero_smul _ _).symm) keep keep

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_actual_intrinsic_shape_isometries_of_one_cap_pay_both_physical_angular_divergences
#print axioms EMClassification.Tod4.c30rTod5_the_actual_one_action_of_a_positive_gravity_cap_also_pays_the_exact_vanishing_second_flux
