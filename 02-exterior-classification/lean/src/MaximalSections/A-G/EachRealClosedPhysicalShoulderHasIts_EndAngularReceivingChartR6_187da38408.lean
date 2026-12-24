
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
variable {K:Set Q}{d:K→ℝ}{A:ActualFillingOriginalInteriorAndTerminalCharts d Q (Sigma J) Ω}
  {L:(ℝ×Ω)≃L[ℝ]SpaceModel}


set_option maxHeartbeats 0 in
/-- Preserve the terminal index as a raw sigma until the stationary
source and physical side have actually been selected. -/
theorem c30rTod5_each_genuine_closed_shoulder_has_one_actual_terminal_index_and_one_physical_stationary_source
    (R:C30RTod5ActualSameTruncationShellRoster A L I)
    (i:I)(x:(ActualFillingDouble d))(side:x.val.2∈R.side i)
    (lo:R.lo i≤d x.val.2)(hi:d x.val.2≤R.hi i):
    ∃ t:(Sigma J), R.label t=i ∧ x.val.2∈(A.terminal t).source ∧
      ∃ q:Bool×Q, x∈R.physicalRoom (.switch t q) := by
  have rows : ∃ t:(Sigma J), R.label t=i ∧ x.val.2∈(A.terminal t).source :=
    R.nativeRoom i x.val.2 side (hi.trans_lt (R.hiLtOpen i))
  refine Exists.elim rows ?_
  intro t ht
  let C := A.closedWrittenDoubleCover.repackNative L
  have eq : (C.chart (.inr t)).source = (A.writtenDoubleChart (.inr t)).source :=
    A.closedWrittenDoubleCover.repackNativeChart_source L (.inr t)
  have rr : x ∈ (A.writtenDoubleChart (.inr t)).source := ht.2
  have keep : x ∈ (C.chart (.inr t)).source :=
    Eq.mpr (congrArg (fun U : Set (ActualFillingDouble d) => x ∈ U) eq) rr
  have h := R.the_actual_signed_distance_chooses_both_true_cutoff_endpoints_in_the_same_native_terminal_room x i side
  exact ⟨t,ht.1,ht.2,(h.2 t ht.1 keep).2 lo hi⟩

set_option maxHeartbeats 0 in
/-- All witnesses, including the angular label read, are on the real
measured shoulder. Selection of the receiving chart does not replace
the original physical event or either actual filling page. -/
theorem c30rTod5_the_same_real_closed_shoulder_has_its_actual_stationary_source_and_its_unchanged_receiving_angle
    (R:C30RTod5ActualSameTruncationShellRoster A L I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(p:I→OpenPartialHomeomorph ℝ ℝ)
    (θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    (labels:R.label=Sigma.fst)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (i:I)(x:(ActualFillingDouble d))(side:x.val.2∈R.side i)
    (lo:R.lo i≤d x.val.2)(hi:d x.val.2≤R.hi i):
    ∃ (j:J i)(q:Bool×Q),
      x∈R.physicalRoom (.switch ⟨i,j⟩ q) ∧ (e i x.val.2.val).2∈(θ i j).source :=by

  have keep := c30rTod5_each_genuine_closed_shoulder_has_one_actual_terminal_index_and_one_physical_stationary_source
    R i x side lo hi
  refine Exists.elim keep ?_
  intro t h
  rcases t with ⟨k,j⟩
  have label : k = i := (congrFun labels (Sigma.mk k j)).symm.trans h.1
  cases label
  let t : (Sigma J) := Sigma.mk i j
  have hpre : x.val.2 ∈ Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ t).source :=
    Eq.mp (congrArg (fun U : Set K => x.val.2 ∈ U) (dom t)) h.2.1
  have hs : x.val.2.val ∈ (c30rTod5PhysicalRimChart e p θ t).source := hpre
  have angular : (e i x.val.2.val).2 ∈ (θ i j).source := hs.2.2
  exact Exists.elim h.2.2 (fun q qr=>⟨j,q,qr,angular⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_genuine_closed_shoulder_has_one_actual_terminal_index_and_one_physical_stationary_source
#print axioms EMClassification.Tod4.c30rTod5_the_same_real_closed_shoulder_has_its_actual_stationary_source_and_its_unchanged_receiving_angle
