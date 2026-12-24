import C30RTod5TheActualMatchedRimPacketsGiveTheWholeCofinalFillingAtlasTogetherWithTheExactPhysicalCappingAndSwitchScales

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {Q I E:Type*}[TopologicalSpace Q][Fintype I][NormedAddCommGroup E][NormedSpace ℝ E]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

private theorem c30rTod5_unsigned_copy_radius_is_the_absolute_value_of_its_exact_signed_coordinate
    {K:Type*}[TopologicalSpace K](d:K→ℝ)(dp:∀q,0≤d q)(x:ActualFillingDouble d):
    |x.val.1|=d x.val.2 :=by
  obtain ⟨⟨b,q⟩,read⟩:=x.property
  have f:x.val.1=(if b then d q else -d q):=(congrArg Prod.fst read).symm
  have s:q=x.val.2:=congrArg Prod.snd read
  rw [f,←s]
  cases b <;> simp [abs_of_nonneg (dp q)]

/-- Read the actual terminal inverse at a genuine point of its target.
This keeps exactly the old physical reference labels, including on
the negative page; signs are discarded only in the radial coefficient,
not in the true stationary clock or in the angular chart. -/
theorem c30rTod5_the_same_signed_terminal_inverse_reads_its_actual_old_orbit_using_exactly_its_own_log_and_angle_columns
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(c:I→ℝ)
    (p:I→OpenPartialHomeomorph ℝ ℝ)(θ:∀i,J i→OpenPartialHomeomorph (Y i) E)
    {φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×E)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σ i,J i) E)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→
      ((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (j:Σi,J i) (z:ℝ×E):
    let C:=A.closedWrittenDoubleCover.repackNative L
    L z∈(C.chart (.inr j)).target→
    let x:=(C.chart (.inr j)).symm (L z)
    let q:=x.val.2.val
    q∈(e j.1).source ∧ |z.1|∈(p j.1).target ∧ z.2∈(θ j.1 j.2).target ∧
      e j.1 q=((p j.1).symm |z.1|,(θ j.1 j.2).symm z.2) ∧
      (e j.1).symm ((p j.1).symm |z.1|,(θ j.1 j.2).symm z.2)=q ∧
      (e j.1 q).1≤c j.1:=by
  intro C Z x q
  have X:x∈(C.chart (.inr j)).source:=(C.chart (.inr j)).map_target Z
  have X':x.val.2∈(A.terminal j).source:=by
    change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inr j)).source at X
    rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inr j)] at X
    exact X
  have xyz:L.symm (C.chart (.inr j) x)=(x.val.1,(A.terminal j x.val.2).2):=by
    change L.symm (L (A.writtenDoubleChart (.inr j) x))=_
    rw [L.symm_apply_apply]
    rfl
  have zz:z=(x.val.1,(A.terminal j x.val.2).2):=by
    rw [(C.chart (.inr j)).right_inv Z,L.symm_apply_apply] at xyz
    exact xyz
  have absd:|x.val.1|=(A.terminal j x.val.2).1.val:=
    (c30rTod5_unsigned_copy_radius_is_the_absolute_value_of_its_exact_signed_coordinate _ A.dnonneg x).trans
      (A.terminal_read j _ X').symm
  have readout:(|z.1|,z.2)=c30rTod5PhysicalRimChart e p θ j q:=by
    rw [zz]
    change (|x.val.1|,(A.terminal j x.val.2).2)=_
    rw [absd]
    exact read j _ X'
  have Y':q∈(c30rTod5PhysicalRimChart e p θ j).source:=by
    rw [dom j] at X'
    exact X'
  have Z' : (|z.1|,z.2)∈(c30rTod5PhysicalRimChart e p θ j).target:=readout.symm ▸
    (c30rTod5PhysicalRimChart e p θ j).map_source Y'
  have eS:q∈(e j.1).source:=Y'.1
  have eY:e j.1 q∈((p j.1).prod (θ j.1 j.2)).source:=Y'.2
  have comp:
      ((p j.1).prod (θ j.1 j.2)) (e j.1 q)=(|z.1|,z.2) :=readout.symm
  have ep:(|z.1|,z.2)∈((p j.1).prod (θ j.1 j.2)).target:=comp ▸
    (((p j.1).prod (θ j.1 j.2)).map_source eY)
  have value:e j.1 q=((p j.1).symm |z.1|,(θ j.1 j.2).symm z.2):=by
    change e j.1 q=((p j.1).prod (θ j.1 j.2)).symm (|z.1|,z.2)
    rw [←comp,((p j.1).prod (θ j.1 j.2)).left_inv eY]
  have cb:(e j.1 q).1≤c j.1:=by
    apply le_of_not_gt;intro gt
    exact x.val.2.property (mem_iUnion.mpr ⟨j.1,eS,gt⟩)
  refine ⟨eS,ep.1,ep.2,value,?_,cb⟩
  rw [←value,(e j.1).left_inv eS]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_signed_terminal_inverse_reads_its_actual_old_orbit_using_exactly_its_own_log_and_angle_columns
