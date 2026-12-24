import C30RTod5TheOriginalAngularFieldsAndSignedRadiusProduceAllThreeCapsOnTheirOwnTruncationR5
namespace EMClassification.C30RSeatEnds
open Set Function Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {M U E:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H:ClassificationInput (M:=M) (S:=U)}
variable {K:Set (C30RBase H)} {d:K→ℝ} {T N:Type*} [Fintype N]
variable {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
variable {L:(ℝ×E)≃L[ℝ]SpaceModel} {R:C30RTod5ActualSameTruncationShellRoster A L N}

def actualPhysicalRimFourMetricOfItsSingleAngleAndSignedCut
    (L:(ℝ×E)≃L[ℝ]SpaceModel)(kind:C30RTod5OriginalCapType)
    (s ε b c κ Γ u:ℝ)(γ:E→L[ℝ]E→L[ℝ]ℝ)(Y W:E):Matrix Ix4 Ix4 ℝ:=
  let r:=match kind with
    | .asymptoticallyFlat=>c30rTod5TrueOuterRadius ε (3*ε-|u/b|)
    | _=>c30rTod5PhysicalSignedEndRadius ε (u/b)
  let a:=c^2*(match kind with
    | .asymptoticallyFlat=>c30rTod5TrueADMEndH s/(c30rTod5TrueADMEndQ s)^2
    | .nondegenerate=>Γ*(κ*r)^2
    | .degenerate=>Γ*r^2)
  let radial:=(match kind with
    | .asymptoticallyFlat=>c30rTod5TrueADMEndH s
    | .nondegenerate=>Γ
    | .degenerate=>Γ/r^2)/b^2
  let screen:=(match kind with | .asymptoticallyFlat=>c30rTod5TrueADMEndH s*r^2 | _=>(1:ℝ)) • γ
  let drift:=c • (match kind with | .asymptoticallyFlat=>0 | .nondegenerate=>Y | .degenerate=>Y+r • W)
  c30rTod5ActualSignedTubeMatrix L a radial screen drift

/-- This is the literal old C30R cap writer, not a separate model in
abstract ADM slots. It can be evaluated in both signed pages. -/
theorem each_actual_installed_cap_has_its_exact_angular_normal_and_time_fields_at_the_original_unmodified_signed_cut
    {S:Set ℝ}(P:C30RTod5OriginalAngularCapSeed R S)(j:T)(s:ℝ)(z:SpaceModel):
    let y:=(L.symm z).2
    let i:=R.label j
    P.producesIntrinsicCaps.writtenModel j s z=actualPhysicalRimFourMetricOfItsSingleAngleAndSignedCut
      L (P.kind i) s (P.scale i) (P.gapUnits i) (P.timeUnits i) (P.κ i) (P.Γ j (s,y)) (L.symm z).1
         (P.γ j (s,y)) (P.Y j (s,y)) (P.W j (s,y)):=rfl

theorem two_original_cap_seeds_on_the_same_physical_cut_and_angle_with_the_same_true_level_one_fields_install_exactly_the_same_entire_metric_on_both_pages_at_one
    {S S':Set ℝ}(P:C30RTod5OriginalAngularCapSeed R S)(Q:C30RTod5OriginalAngularCapSeed R S')
    (kind:Q.kind=P.kind)(scale:Q.scale=P.scale)(gap:Q.gapUnits=P.gapUnits)
    (time:Q.timeUnits=P.timeUnits)(kappa:Q.κ=P.κ)
    (same:∀j y,Q.Γ j (1,y)=P.Γ j (1,y) ∧ Q.γ j (1,y)=P.γ j (1,y) ∧
      Q.Y j (1,y)=P.Y j (1,y) ∧ Q.W j (1,y)=P.W j (1,y)):
    ∀j z,Q.producesIntrinsicCaps.writtenModel j 1 z=P.producesIntrinsicCaps.writtenModel j 1 z:=by
  intro j z
  have h:=same j (L.symm z).2
  rw [each_actual_installed_cap_has_its_exact_angular_normal_and_time_fields_at_the_original_unmodified_signed_cut,
    each_actual_installed_cap_has_its_exact_angular_normal_and_time_fields_at_the_original_unmodified_signed_cut]
  simp only [kind,scale,gap,time,kappa,h.1,h.2.1,h.2.2.1,h.2.2.2]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_actual_installed_cap_has_its_exact_angular_normal_and_time_fields_at_the_original_unmodified_signed_cut
#print axioms EMClassification.C30RSeatEnds.two_original_cap_seeds_on_the_same_physical_cut_and_angle_with_the_same_true_level_one_fields_install_exactly_the_same_entire_metric_on_both_pages_at_one
