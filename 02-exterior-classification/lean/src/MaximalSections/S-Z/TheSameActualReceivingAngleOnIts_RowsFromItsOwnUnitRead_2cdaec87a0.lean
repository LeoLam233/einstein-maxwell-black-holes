import C30RTod6TheActualHeterogeneousCanonicalCapTensorReadsItsExactRankChangeAndBothRequiredAngularPowerCancellationsFromOnlyItsOriginalMeasuredAngularMotion
import C30RSeatEndsTheSameInstalledEndCapThroughItsActualNamedPhysicalAngleWritesAllFourIntrinsicCoefficientsOnTheWholeReceivingRoomBeforeAnyPowerTestR4
import C30RTod5TheActualCanonicalAngularCapFieldsInTheSameHeterogeneousBookR6
import C30RTod5TheFourWrittenRankRowsPassFromOneMeasuredUnitSectionToTheSameInstalledCapWithoutExpandingItsAngularBook
import C30RTod5TheSameOriginalCofinalCutPaysAllItsPositiveGravityShouldersFromTheRegisteredAngularCapFamilyR3

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)

variable {Q I:Type*}[TopologicalSpace Q][ChartedSpace SpaceModel Q][Fintype I]
  {Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Idx" => Option I
local notation "Ang" => C30RTod5SharpRimAngle Y
local notation "Nov" => C30RTod5SharpRimVectorModel (I:=I)
local notation "Aw" => Sigma (C30RTod5SharpRimAngle Y)

set_option maxHeartbeats 0 in
/-- This is the exact concrete receiving-angle rank of the same installed
cap and unit restriction. Its old equalities follow directly from the
unit formula in this very chart; no transport through a generic collection
of model types or a new physical old book occurs. -/
theorem c30rTod5_the_same_selected_heterogeneous_end_angle_has_all_four_rank_rows_in_its_literal_installed_book
    (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y):
    letI:=B.ch
    ∀(G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang)
      (tr:∀i:Idx,Ang i→ℝ×ℝ×ℝ)(i:I)(j:Y i)(s:ℝ)(z:Ω)(zt:z∈(B.angle (some i) j).target)
      (Γ:ℝ×Ω→ℝ)(γ:ℝ×Ω→Ω→L[ℝ]Ω→L[ℝ]ℝ)(Yf Wf:ℝ×Ω→Ω),
      let A:Aw:=⟨some i,j⟩
      let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G (fun i:Idx=>i.isSome) tr
      (∀w,Γ w=G'.capGamma B.angle A w ∧ γ w=G'.capScreen B.angle A w ∧
        Yf w=G'.capY B.angle A w ∧ Wf w=G'.capW B.angle A w)→
      let D:=Γ (1,z)
      let g:=γ (1,z)
      let Y₀:=Yf (1,z)
      let W₀:=Wf (1,z)
      let U:=tr (some i) ((B.angle (some i) j).symm z)
      let L:=actualAngularCapCanonicalFactor s (g Y₀ Y₀) U.1 U.2.1 U.2.2
      Γ (s,z)=L*D ∧ γ (s,z)=L • c30rTod5NativeSharpEndScreen g Y₀ (actualAngularCapJitter s) ∧
        Yf (s,z)=Y₀ ∧ Wf (s,z)=W₀:=by
  letI:=B.ch
  intro G tr i j s z zt Γ γ Yf Wf A G' lit D g Y₀ W₀ U L
  let d₁:ℝ:=G.capGamma B.angle A (1,z)
  let g₁:Ω→L[ℝ]Ω→L[ℝ]ℝ:=G.capScreen B.angle A (1,z)
  let y₁:Ω:=G.capY B.angle A (1,z)
  let w₁:Ω:=G.capW B.angle A (1,z)
  have paid(t:ℝ):
      let m:=actualAngularCapCanonicalFactor t (g₁ y₁ y₁) U.1 U.2.1 U.2.2
      G'.capGamma B.angle A (t,z)=m*d₁ ∧
      G'.capScreen B.angle A (t,z)=m • c30rTod5NativeSharpEndScreen g₁ y₁ (actualAngularCapJitter t) ∧
      G'.capY B.angle A (t,z)=y₁ ∧ G'.capW B.angle A (t,z)=w₁:=
    c30rTod6_the_true_angular_book_and_its_original_three_Ernst_traces_read_the_same_rank_one_perturbation_in_the_actual_terminal_chart
      G (fun i:Idx=>i.isSome) tr B.angle A (by rfl) B.angleSmooth B.angleInvSmooth (t,z) zt
  obtain ⟨Γ₁,γ₁,Y₁,W₁⟩:=paid 1
  obtain ⟨sameΓ,sameγ⟩:=
    the_unit_canonical_parameter_leaves_the_identical_chosen_cap_gram_and_all_scalar_multipliers_untouched_at_each_actual_receiving_point
      g₁ y₁ U.1 U.2.1 U.2.2
  let h₁:=actualAngularCapCanonicalFactor 1 (g₁ y₁ y₁) U.1 U.2.1 U.2.2
  have aa:G'.capGamma B.angle A (1,z)=d₁:=
    Γ₁.trans ((congrArg (fun r:ℝ=>r*d₁) sameΓ).trans (one_mul _))
  have bb:G'.capScreen B.angle A (1,z)=g₁:=
    γ₁.trans ((congrArg₂ (fun (r:ℝ) (K:Ω→L[ℝ]Ω→L[ℝ]ℝ)=>r • K) (show h₁=1 from sameΓ) sameγ).trans (one_smul ℝ g₁))
  obtain ⟨lΓ,lγ,lY,lW⟩:=lit (1,z)
  exact c30rTod5_four_already_measured_cap_rank_rows_transfer_to_their_exact_installed_coefficient_reads
    s U D d₁ (Γ (s,z)) (G'.capGamma B.angle A (s,z))
    g g₁ (γ (s,z)) (G'.capScreen B.angle A (s,z))
    Y₀ y₁ (Yf (s,z)) (G'.capY B.angle A (s,z))
    W₀ w₁ (Wf (s,z)) (G'.capW B.angle A (s,z))
    ⟨lΓ.trans aa,lγ.trans bb,lY.trans Y₁,lW.trans W₁⟩ (lit (s,z)) (paid s)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_selected_heterogeneous_end_angle_has_all_four_rank_rows_in_its_literal_installed_book
