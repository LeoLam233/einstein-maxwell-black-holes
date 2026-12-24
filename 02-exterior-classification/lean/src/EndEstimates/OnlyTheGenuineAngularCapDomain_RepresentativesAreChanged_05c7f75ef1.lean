import C30RSeatEndsTheActualOldMetricAndTheOneEndModelWithItsOwnCutoffOnAGenuineSwitchRoomDoNotUseTheOtherInactiveRoomIndices
import C30RTod5TheOriginalAngularFieldsAndSignedRadiusProduceAllThreeCapsOnTheirOwnTruncationR5
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M U E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : ClassificationInput (M:=M) (S:=U)}
variable {K : Set (C30RBase H)} {d : K→ℝ} {T I : Type*} [Fintype I]
variable {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
variable {L : (ℝ×E)≃L[ℝ]SpaceModel} {band : Set ℝ}
variable {R : C30RTod5ActualSameTruncationShellRoster A L I}

structure C30RTod6FourWrittenCapRows (T E:Type*)[NormedAddCommGroup E][NormedSpace ℝ E] where
  Γ:T→ℝ×E→ℝ
  γ:T→ℝ×E→E→L[ℝ]E→L[ℝ]ℝ
  Y:T→ℝ×E→E
  W:T→ℝ×E→E

def C30RTod6FourWrittenCapRows.readSame (S:C30RTod6FourWrittenCapRows T E)
    (P:C30RTod5OriginalAngularCapSeed R band):Prop:=
 ∀j (z:ℝ×E),z∈band×ˢ (Prod.snd '' (A.terminal j).target)→
   S.Γ j z=P.Γ j z ∧ S.γ j z=P.γ j z ∧ S.Y j z=P.Y j z ∧ S.W j z=P.W j z

/-- Smoothness and angular compatibility depend only on the points of the actual
terminal target. No inverse-map identity is imposed at off-chart coordinates. -/
def C30RTod6FourWrittenCapRows.actualRepresentative (S:C30RTod6FourWrittenCapRows T E)
    (P:C30RTod5OriginalAngularCapSeed R band)(same:S.readSame P):C30RTod5OriginalAngularCapSeed R band := { P with
  Γ:=S.Γ
  γ:=S.γ
  Y:=S.Y
  W:=S.W
  smooth:=by
    intro j
    obtain ⟨g,h,v,w⟩:=P.smooth j
    exact ⟨g.congr (fun z hz=>(same j z hz).1),h.congr (fun z hz=>(same j z hz).2.1),
      v.congr (fun z hz=>(same j z hz).2.2.1),w.congr (fun z hz=>(same j z hz).2.2.2)⟩
  positive:=by
    intro j z hz
    rw [(same j z hz).1,(same j z hz).2.1]
    exact P.positive j z hz
  angularChange:=by
    intro j k labels
    obtain ⟨f,reads,geom⟩:=P.angularChange j k labels
    refine ⟨f,reads,?_⟩
    intro q h s hs
    let a:ℝ×E:=(s,(A.terminal j q).2)
    let b:ℝ×E:=(s,(A.terminal k q).2)
    have aok:a∈band×ˢ(Prod.snd '' (A.terminal j).target):=⟨hs,mem_image_of_mem Prod.snd ((A.terminal j).map_source h.1)⟩
    have bok:b∈band×ˢ(Prod.snd '' (A.terminal k).target):=⟨hs,mem_image_of_mem Prod.snd ((A.terminal k).map_source h.2)⟩
    obtain ⟨ga,ha,ya,wa⟩:=same j a aok
    obtain ⟨gb,hb,yb,wb⟩:=same k b bok
    let Z:=fderiv ℝ f a.2
    change S.Γ j a=S.Γ k b ∧ (∀u v,S.γ k b (Z u) (Z v)=S.γ j a u v) ∧
      Z (S.Y j a)=S.Y k b ∧ Z (S.W j a)=S.W k b
    rw [ga,gb,ha,hb,ya,yb,wa,wb]
    exact geom q h s hs }

/-- A raw cap evaluation is pointwise in these four angular entries and uses
the original signed radius and units of its given chart. -/
private def unchangedCapTupleAt6 (P:C30RTod5OriginalAngularCapSeed R band)
    (j:T)(s:ℝ)(y:SpaceModel)(Γ:ℝ)(γ:E→L[ℝ]E→L[ℝ]ℝ)(V W:E):Matrix Ix4 Ix4 ℝ:=
 let i:=R.label j
 let ℓ:=(L.symm y).1/P.gapUnits i
 let b:=match P.kind i with
  | .asymptoticallyFlat=>c30rTod5TrueOuterRadius (P.scale i) (3*P.scale i-|ℓ|)
  | _=>c30rTod5PhysicalSignedEndRadius (P.scale i) ℓ
 let a:=(P.timeUnits i)^2*(match P.kind i with
  | .asymptoticallyFlat=>c30rTod5TrueADMEndH s/(c30rTod5TrueADMEndQ s)^2
  | .nondegenerate=>Γ*(P.κ i*b)^2
  | .degenerate=>Γ*b^2)
 let r:=(match P.kind i with
  | .asymptoticallyFlat=>c30rTod5TrueADMEndH s
  | .nondegenerate=>Γ
  | .degenerate=>Γ/(b^2))/(P.gapUnits i)^2
 let h:=(match P.kind i with
  | .asymptoticallyFlat=>c30rTod5TrueADMEndH s*b^2
  | _=>(1:ℝ)) • γ
 let Z:=(P.timeUnits i) • (match P.kind i with
  | .asymptoticallyFlat=>0
  | .nondegenerate=>V
  | .degenerate=>V+b • W)
 c30rTod5ActualSignedTubeMatrix L a r h Z

theorem c30rTod6_the_whole_physical_cap_matrix_is_independent_of_its_rows_outside_the_actual_signed_chart
    (P:C30RTod5OriginalAngularCapSeed R band)(S:C30RTod6FourWrittenCapRows T E)(same:S.readSame P)
    (j:T)(s:ℝ)(sm:s∈band)(y:SpaceModel)(ym:y∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target):
    (S.actualRepresentative P same).producesIntrinsicCaps.writtenModel j s y=P.producesIntrinsicCaps.writtenModel j s y:=by
 let z:ℝ×E:=(s,(L.symm y).2)
 have W: L.symm y∈(A.writtenDoubleChart (.inr j)).target:=
   (A.closedWrittenDoubleCover.repackNativeChart_target L (.inr j) y).mp ym
 change actualFillingAbsCollarCoord (L.symm y)∈(A.terminal j).target at W
 have zM:z∈band×ˢ(Prod.snd '' (A.terminal j).target):=⟨sm,mem_image_of_mem Prod.snd W⟩
 obtain ⟨g,h,v,w⟩:=same j z zM
 change unchangedCapTupleAt6 P j s y (S.Γ j z) (S.γ j z) (S.Y j z) (S.W j z)=
      unchangedCapTupleAt6 P j s y (P.Γ j z) (P.γ j z) (P.Y j z) (P.W j z)
 rw [g,h,v,w]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.C30RTod6FourWrittenCapRows.actualRepresentative
#print axioms EMClassification.Tod4.c30rTod6_the_whole_physical_cap_matrix_is_independent_of_its_rows_outside_the_actual_signed_chart
