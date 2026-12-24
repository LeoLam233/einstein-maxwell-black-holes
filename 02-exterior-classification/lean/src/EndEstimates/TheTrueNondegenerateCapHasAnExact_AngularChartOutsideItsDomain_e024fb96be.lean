import C30RTod6OnlyTheGenuineAngularCapDomainDeterminesItsPhysicalTensorAndEveryTrueSwitchTraceEvenWhenOffChartCoordinateRepresentativesAreChanged
import C30RTod6TheActualHeterogeneousCanonicalCapTensorReadsItsExactRankChangeAndBothRequiredAngularPowerCancellationsFromOnlyItsOriginalMeasuredAngularMotion
namespace EMClassification.Tod4
open Set Function C30RSeatEnds Tod3.StationaryTransform
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
universe uY uI
local notation "Ω" => (ℝ×ℝ)
variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace U][ChartedSpace SpaceModel U][IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
 {H:ClassificationInput (M:=M) (S:=U)} {K:Set (C30RBase H)} {d:K→ℝ} {I T:Type*}[Fintype I]
 {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ω}
 {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{band:Set ℝ}

def c30rTod6OrdinaryAngularCanonicalWrittenRows
 (O:C30RTod5OriginalAngularCapSeed R ({1}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R band)
 (tr:T→Ω→ℝ×ℝ×ℝ):C30RTod6FourWrittenCapRows T Ω:=
 let h:=fun (j:T) (z:ℝ×Ω)=>
    let g:=O.γ j (1,z.2)
    let v:=O.Y j (1,z.2)
    let a:=tr j z.2
    actualAngularCapCanonicalFactor z.1 (g v v) a.1 a.2.1 a.2.2
 {Γ:=fun j z=>h j z*O.Γ j (1,z.2)
  γ:=fun j z=>h j z • c30rTod5NativeSharpEndScreen (O.γ j (1,z.2)) (O.Y j (1,z.2)) (actualAngularCapJitter z.1)
  Y:=fun j z=>O.Y j (1,z.2)
  W:=F.W}

/-- Only the representatives of the three slots outside the genuine angular chart
are chosen here; all values, jets, units and changes on every actual chart remain
those of the same installed cap, including charts of other kinds. -/
def c30rTod6PrescribeOffChartAngularRows (F:C30RTod5OriginalAngularCapSeed R band)
 (rows:C30RTod6FourWrittenCapRows T Ω):C30RTod6FourWrittenCapRows T Ω:=by
 classical
 let target(j:T):Set Ω:=Prod.snd '' (A.terminal j).target
 exact {
  Γ:=fun j z=>if z.2∈target j then F.Γ j z else rows.Γ j z
  γ:=fun j z=>if z.2∈target j then F.γ j z else rows.γ j z
  Y:=fun j z=>if z.2∈target j then F.Y j z else rows.Y j z
  W:=F.W}

theorem c30rTod6_prescribing_angular_values_only_outside_the_real_terminal_domain_keeps_the_entire_physical_book
 (F:C30RTod5OriginalAngularCapSeed R band)(rows:C30RTod6FourWrittenCapRows T Ω):
 (c30rTod6PrescribeOffChartAngularRows F rows).readSame F:=by
 classical
 intro j z hz
 simp only [c30rTod6PrescribeOffChartAngularRows,if_pos hz.2,true_and,and_self]

def c30rTod6RealAngularCapWithItsCanonicalOffTargetRows
 (O:C30RTod5OriginalAngularCapSeed R ({1}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R band)
 (tr:T→Ω→ℝ×ℝ×ℝ):C30RTod5OriginalAngularCapSeed R band:=
 let S:=c30rTod6OrdinaryAngularCanonicalWrittenRows O F tr
 (c30rTod6PrescribeOffChartAngularRows F S).actualRepresentative F
   (c30rTod6_prescribing_angular_values_only_outside_the_real_terminal_domain_keeps_the_entire_physical_book F S)

theorem c30rTod6_the_original_rank_one_formula_in_the_actual_angular_chart_alone_pays_the_complete_written_cap_input_on_both_closed_shoulders
 (O:C30RTod5OriginalAngularCapSeed R ({1}:Set ℝ))(F:C30RTod5OriginalAngularCapSeed R band)
 (tr:T→Ω→ℝ×ℝ×ℝ)(j:T)(s:ℝ)
 (physical:∀q∈Prod.snd '' (A.terminal j).target,
  let S:=c30rTod6OrdinaryAngularCanonicalWrittenRows O F tr
  F.Γ j (s,q)=S.Γ j (s,q) ∧ F.γ j (s,q)=S.γ j (s,q) ∧ F.Y j (s,q)=S.Y j (s,q)):
 let C:=c30rTod6RealAngularCapWithItsCanonicalOffTargetRows O F tr
 let S:=c30rTod6OrdinaryAngularCanonicalWrittenRows O F tr
 (∀q:Ω,C.Γ j (s,q)=S.Γ j (s,q) ∧ C.γ j (s,q)=S.γ j (s,q) ∧ C.Y j (s,q)=S.Y j (s,q)) ∧
 (∀k p,p∈band→Set.EqOn (C.producesIntrinsicCaps.writtenModel k p)
  (F.producesIntrinsicCaps.writtenModel k p) ((A.closedWrittenDoubleCover.repackNative L).chart (.inr k)).target):=by
 classical
 intro C S
 refine ⟨?_,?_⟩
 · intro q
   by_cases g:q∈Prod.snd '' (A.terminal j).target
   · simpa only [C,c30rTod6RealAngularCapWithItsCanonicalOffTargetRows,C30RTod6FourWrittenCapRows.actualRepresentative,
       c30rTod6PrescribeOffChartAngularRows,if_pos g] using physical q g
   · simp only [C,c30rTod6RealAngularCapWithItsCanonicalOffTargetRows,C30RTod6FourWrittenCapRows.actualRepresentative,
       c30rTod6PrescribeOffChartAngularRows,if_neg g,S,and_self]
 · intro k p hp y hy
   exact c30rTod6_the_whole_physical_cap_matrix_is_independent_of_its_rows_outside_the_actual_signed_chart F
    (c30rTod6PrescribeOffChartAngularRows F S)
    (c30rTod6_prescribing_angular_values_only_outside_the_real_terminal_domain_keeps_the_entire_physical_book F S) k p hp y hy
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_original_rank_one_formula_in_the_actual_angular_chart_alone_pays_the_complete_written_cap_input_on_both_closed_shoulders
