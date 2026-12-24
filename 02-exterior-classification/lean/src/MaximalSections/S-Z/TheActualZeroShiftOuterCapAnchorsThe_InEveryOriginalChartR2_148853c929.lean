import C30RTod5TheOriginalAngularFieldsAndSignedRadiusProduceAllThreeCapsOnTheirOwnTruncationR5
import C30RTod5TheActualFillingClockIsTemporalOnItsOwnRealEndBufferR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open C30RTod5ActualSameTruncationShellRoster
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {K : Set (C30RBase H)} {d : K→ℝ} {T E N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype N]
variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q : ActualNormalizedErnstPotentials H}
  {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel}
  {R : C30RTod5ActualSameTruncationShellRoster A L N} {S₀ : Set ℝ}

private theorem c30rTod5_outer_stationary_spatial_congruence_preserves_the_exact_Killing_component
    (J : Matrix Ix3 Ix3 ℝ) (G : Matrix Ix4 Ix4 ℝ) :
    ((actualFillingStationaryBlock J).transpose*G*actualFillingStationaryBlock J) 0 0=G 0 0 := by
  let B := actualFillingStationaryBlock J
  have h : B 0 0=1 := rfl
  have h' (i : Ix3) : B i.succ 0=0 := rfl
  change ((B.transpose*G)*B) 0 0=G 0 0
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [h,h',mul_zero,mul_one,Finset.sum_const_zero,add_zero]
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply,h,h',one_mul,zero_mul,Finset.sum_const_zero,add_zero]

/-- On a genuine cap of the distinguished asymptotically flat end the
same written model has exactly zero shift. Both the Killing vector
and the exact affine temporal covector are therefore timelike there.
The observer's genuine switch coefficient has already reached one.
These are all facts about this single physical cap point, including
when the point is read in a different chosen native chart. -/
theorem c30rTod5_the_actual_asymptotically_flat_cap_provides_both_same_physical_time_signs_and_its_exact_clock_observer
    (P : C30RTod5OriginalAngularCapSeed R S₀)
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (wm : W.model=P.producesIntrinsicCaps.writtenModel)
    (old : Bool×C30RBase H) (terminal : T)
    (j : T) (af : P.kind (R.label j)=.asymptoticallyFlat)
    (x : ActualFillingDouble d) (X : x∈R.physicalRoom (.cap j))
    (i : C30RTod5SignedFillIndex H T)
    (X' : x∈((A.closedWrittenDoubleCover.repackNative L).chart i).source) :
    R.observerJoinCoefficient x=1 ∧ ∀ s∈S₀,
      let y := (A.closedWrittenDoubleCover.repackNative L).chart i x
      let G := (W.actualWholePhysicalFill old terminal).actualTensor s i y
      (G⁻¹) 0 0<0 ∧ G 0 0<0 := by
  let C := A.closedWrittenDoubleCover.repackNative L
  let F := W.actualWholePhysicalFill old terminal
  let e : C30RTod5SignedFillIndex H T := .inr j
  have step : x∈(C.chart e).source ∧ x.val.2∈R.side (R.label j) ∧ d x.val.2<R.lo (R.label j) := X
  have lohi := (R.loLtHi (R.label j))
  have yhi : d x.val.2≤R.hi (R.label j) := (step.2.2.trans lohi).le
  have chi : R.hi (R.label j)<R.observerBufferRadius (R.label j) := by
    dsimp only [observerBufferRadius]
    linarith only [R.hiLtOpen (R.label j)]
  refine ⟨?_,?_⟩
  · rw [R.observerJoinCoefficient_on_actual_end x (R.label j) step.2.1]
    exact (c30rTod5_actual_radial_fill_cutoff_lives_in_the_same_physical_units _ _ chi).2.2.1 _ yhi
  intro s S y G
  have below : d x.val.2<R.hiOpen (R.label j) :=
    yhi.trans_lt (R.hiLtOpen (R.label j))
  have V : x∈R.actualTemporalEndZone := mem_iUnion.mpr ⟨R.label j,step.2.1,below⟩
  refine ⟨W.actualClockInTheWholeRealTemporalBuffer old terminal s S i x X' V,?_⟩
  let z := C.chart e x
  let B := P.producesIntrinsicCaps
  let a := B.timeWeight j (s,z)
  have Y : z∈(C.chart e).target := (C.chart e).map_source step.1
  have ap : 0<a := (B.physical j (s,z) ⟨S,Y⟩).1
  have drift : B.drift j (s,z)=0 := by
    change (P.timeUnits (R.label j)) • (match P.kind (R.label j) with
      | .asymptoticallyFlat => (0:E)
      | .nondegenerate => _
      | .degenerate => _)=0
    rw [af]
    simp only [smul_zero]
  have mod := (B.actualModelRead j s z S Y).2 (eAxis 0) (eAxis 0)
  have axis : c30rTod5TrueSignedTubeColumns L (eAxis 0)=(1,0,0) := by
    unfold c30rTod5TrueSignedTubeColumns
    rw [actual_axisRepack_axis0,map_zero]
    rfl
  have ev (M : Matrix Ix4 Ix4 ℝ) : actualFillingPair4 M (eAxis 0) (eAxis 0)=M 0 0 := by
    unfold actualFillingPair4
    simp [eAxis]
  rw [ev,axis,drift] at mod
  have neg : B.writtenModel j s z 0 0<0 := by
    have H : B.writtenModel j s z 0 0= -a := by
      simpa only [c30rTod5StationaryPhysicalCappedTube,one_mul,mul_one,mul_zero,
        smul_zero,zero_add,add_zero,map_zero,ContinuousLinearMap.zero_apply,a] using mod
    exact H.trans_lt (neg_lt_zero.mpr ap)
  let P₀ := (W.physicalRoomBook old terminal).physicalFilling
  have X₀ : x∈P₀.room (.cap j) := X
  have model : F.actualTensor s e z=W.model j s z := by
    exact P₀.actual_physical_filling_reads_its_written_home s S (.cap j) x X₀
  have Q₀ : F.actualTensor s e z 0 0<0 := by
    rw [model,wm]
    exact neg
  let J := actualSpatialJacobian (C.trueTransition i e) y
  have congr : G=(actualFillingStationaryBlock J).transpose*(F.actualTensor s e z)*actualFillingStationaryBlock J :=
    F.glued_covariance S i e x ⟨X',step.1⟩
  rw [congr,c30rTod5_outer_stationary_spatial_congruence_preserves_the_exact_Killing_component]
  exact Q₀

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_asymptotically_flat_cap_provides_both_same_physical_time_signs_and_its_exact_clock_observer