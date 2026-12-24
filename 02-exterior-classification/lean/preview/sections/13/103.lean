
import C30RTod5TheLiteralPhysicalRadiusSelectsTheUnmodifiedRoomOrTheSameChosenNativeCapAndTrueTransitionOnBothPages
import C30RTod5TheActualCofinalRadiusMakesItsRealObserverBuffersClosedAndKeepsTheEntireEarlierCausalFootprintUnroundedR2

namespace EMClassification.Tod4
open Set Filter Function
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

variable {Q I:Type*}[TopologicalSpace Q][Fintype I]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

local notation "Ω" => (ℝ×ℝ)
local notation "T" => (Σ i,J i)
variable {K:Set Q}{d:K→ℝ}{A:ActualFillingOriginalInteriorAndTerminalCharts d Q (Sigma J) Ω}
  {L:(ℝ×Ω)≃L[ℝ]SpaceModel}
local notation "X" => ActualFillingDouble d

/-- All witnesses, including the angular label read, are on the real
measured shoulder. Selection of the receiving chart does not replace
the original physical event or either actual filling page. -/
theorem c30rTod5_at_each_true_closed_shoulder_the_same_actual_physical_point_has_one_genuine_stationary_source_and_its_unchanged_angular_label
    (R:C30RTod5ActualSameTruncationShellRoster A L I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(p:I→OpenPartialHomeomorph ℝ ℝ)
    (θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    (labels:R.label=Sigma.fst)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (i:I)(x:X)(side:x.val.2∈R.side i)
    (lo:R.lo i≤d x.val.2)(hi:d x.val.2≤R.hi i):
    ∃ (j:J i)(q:Bool×Q),
      x∈R.physicalRoom (.switch ⟨i,j⟩ q) ∧ (e i x.val.2.val).2∈(θ i j).source :=by
  obtain ⟨t,tl,tS⟩:=R.nativeRoom i x.val.2 side (hi.trans_lt (R.hiLtOpen i))
  have idx:t.1=i:=(congrFun labels t).symm.trans tl
  obtain ⟨l,j⟩:=t
  change l=i at idx
  subst l
  let C:=A.closedWrittenDoubleCover.repackNative L
  have r:x∈(C.chart (.inr ⟨i,j⟩)).source:=by
    change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr ⟨i,j⟩)).source
    rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inr ⟨i,j⟩)]
    exact tS
  obtain ⟨q,rr⟩:=(R.the_actual_signed_distance_chooses_both_true_cutoff_endpoints_in_the_same_native_terminal_room x i side).2
    ⟨i,j⟩ tl r |>.2 lo hi
  rw [dom] at tS
  change x.val.2.val∈(e i).source ∧ (e i x.val.2.val)∈((p i).prod (θ i j)).source at tS
  exact ⟨j,q,rr,tS.2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_at_each_true_closed_shoulder_the_same_actual_physical_point_has_one_genuine_stationary_source_and_its_unchanged_angular_label
