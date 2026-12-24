import C30RSeatEndsTheActualNonlinearSwitchInstalledOnTheSameClosedDoubleReadsItsEntireConformallyNormalizedPositiveGravityFourMetricInTheGenuineFoliatedCoordinatesR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {B I J L:Type*} [TopologicalSpace B] {d:B→ℝ} {S:Set ℝ}
variable {C:ActualPhysicalDoubleChartCover d I SpaceModel}


/-- The conditions are readings of the raw field, the cap, and the cut itself.
The filled metric, its temporal endpoints, and symmetry are conclusions. -/
theorem the_actual_registered_signed_switch_in_its_genuine_positive_gravity_coframe_reads_both_original_physical_endpoints_and_its_own_cutoff_on_the_whole_local_germ
 (W:C30RTod5PhysicalRawAndModelSource C S J L)(j:J)(l:L)(kind:W.kind j=.switch l)
 (s:ℝ)(ss:s∈S)(z:SpaceTimeModel)(pts:SpaceTimeModel→ActualFillingDouble d)
 (P:SpaceTimeModel→Matrix Ix4 Ix4 ℝ)(ε:ℝ)(ep:ε≠0)
 (raw model:Cov2)(χ:SpaceTimeModel→ℝ):
 let pos:=fun w=>C.chart (W.home j) (pts w)
 let read:=fun (g:SpaceModel→Matrix Ix4 Ix4 ℝ)(w:SpaceTimeModel)=>(ε⁻¹^2) • ((P w).transpose*g (pos w)*P w)
 let actual:=read (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home j))
 (∀ᶠ w in 𝓝 z,pts w∈W.room j ∧ IsUnit (P w).det ∧ P w 0 0≠0 ∧ ∀i:Ix3,P w 0 i.succ=0)→
 (read (W.G j s)=ᶠ[𝓝 z]raw) → (read (W.M j s)=ᶠ[𝓝 z]model) →
 (fun w=>W.cut j (pos w))=ᶠ[𝓝 z]χ→
 actual=ᶠ[𝓝 z](fun w=>c30rTod5GenuineNativeTemporalCutoff (raw w) (model w) (χ w)) ∧
 raw z∈genuineTemporalTerminalMatrixRoom ∧ model z∈genuineTemporalTerminalMatrixRoom ∧ (actual z).transpose=actual z:=by
 intro pos read actual live rg mg cut
 have each:∀ᶠ w in 𝓝 z,actual w=c30rTod5GenuineNativeTemporalCutoff (raw w) (model w) (χ w) ∧
    raw w∈genuineTemporalTerminalMatrixRoom ∧ model w∈genuineTemporalTerminalMatrixRoom ∧ (actual w).transpose=actual w:=by
   filter_upwards [live,rg,mg,cut] with w ⟨hw,pu,pt,px⟩ hr hm hc
   obtain ⟨a,b,c,f⟩:=the_installed_original_closed_switch_after_its_genuine_positive_gravity_scale_has_exactly_the_same_normalized_ADM_endpoints_and_actual_symmetric_four_matrix W j l kind s ss (pts w) hw (P w) pu pt px ε ep
   change read (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home j)) w =
     c30rTod5GenuineNativeTemporalCutoff (read (W.G j s) w) (read (W.M j s) w) (W.cut j (pos w)) at a
   change read (W.G j s) w∈genuineTemporalTerminalMatrixRoom at b
   change read (W.M j s) w∈genuineTemporalTerminalMatrixRoom at c
   rw [hr,hm,hc] at a
   exact ⟨a,hr ▸ b,hm ▸ c,f⟩
 exact ⟨each.mono (fun _ h=>h.1),each.self_of_nhds.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_registered_signed_switch_in_its_genuine_positive_gravity_coframe_reads_both_original_physical_endpoints_and_its_own_cutoff_on_the_whole_local_germ
