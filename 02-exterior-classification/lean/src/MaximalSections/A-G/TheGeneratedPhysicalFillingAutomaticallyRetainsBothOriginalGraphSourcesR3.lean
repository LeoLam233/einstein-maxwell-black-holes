import C30RTod5TheSamePhysicalCappedTubesProduceTheModelOfTheActualTruncationR4

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {K : Set (C30RBase H)} {d : K→ℝ} {T E N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype N]

namespace C30RTod5PhysicalEndModelsForTheSameRadialRoster

variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q : ActualNormalizedErnstPotentials H}
  {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {S₀ : Set ℝ}
  {R : C30RTod5ActualSameTruncationShellRoster A L N}

theorem genuineOldDistancePositive (R : C30RTod5ActualSameTruncationShellRoster A L N)
    (q : K) (R₀ : q∉R.baseClosed) : 0<d q := by
  by_contra! Q
  have q₀ : d q=0 := le_antisymm Q (A.dnonneg q)
  obtain ⟨l,x⟩ := R.allJoins q q₀
  exact R₀ (mem_iUnion.mpr ⟨l,x,by rw [q₀]; exact (R.loPositive l).le.trans (R.loLtHi l).le⟩)

/-- The filled comparison family constructed from the original data
has its ORIGINAL chart on the unchanged region of each copy, with
all four true metric slots exactly those of that same original
stationary product at every real time. This removes the separate
per-chart registration hypothesis from the cofinal maximal graph
limit. Which end gets truncated has already been decided by the
actual marked physical shells. -/
theorem originalGraphRoomsArePartOfTheActualConstructedPhysicalFilling
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (oldDefault : Bool×C30RBase H) (terminalDefault : T) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    ∃ C : ActualSpatialMetricAtlas (ActualFillingDouble d),
    ∃ F : C30RTod5ActualSameFillingSharpFamily C,
      (∀ p i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 i j)
        (S₀×ˢ(C.chart p).target)) ∧
      (∀ s∈S₀,∀ p y,y∈(C.chart p).target→∃ L' : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (L' u) (L' v)) ∧
      ∀ (p q : K),p∉R.baseClosed→q∉R.baseClosed→q.val∈(extChartAt CutModel p.val).source→
        ∀ b : Bool,
          let x := actualFillingDoubleIncl d b p
          let r := actualFillingDoubleIncl d b q
          let y := (extChartAt CutModel p.val) q.val
          r∈(C.chart x).source ∧ C.chart x r=y ∧
          ∀ s∈S₀,∀ t : ℝ,F.G s x y=c30rGSharpFromOriginal D Q p.val s (actualAxisRepack.symm (t,y)) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  let B := W.physicalRoomBook oldDefault terminalDefault
  let F := B.physicalFilling
  let C := A.closedWrittenDoubleCover.repackNative L
  apply c30rTod5_the_same_physical_filling_witnesses_the_actual_centered_graph_registration_on_both_copies
    D Q A L F R.baseClosedᶜ (genuineOldDistancePositive R) W.native W.nativeEnter
  intro _ p q P Q' e b
  let a : Bool×C30RBase H := (b,p.val)
  let k : C30RTod5ActualFillRoomIndex (C30RBase H) T := .original a
  let i : C30RTod5SignedFillIndex H T := .inl a
  let x := actualFillingDoubleIncl d b q
  have dp : 0<d q := genuineOldDistancePositive R q Q'
  have qq : q∈(A.core p.val).source := W.nativeEnter p.val q dp e
  have oc : x∈(C.chart i).source := by
    change x∈(A.closedWrittenDoubleCover.repackNativeChart L i).source
    rw [A.closedWrittenDoubleCover.repackNativeChart_source L i]
    exact (A.originalChartReadsSameCopyAndExactJoin.1 b p.val q qq).1
  have xx : x∈F.room k := ⟨oc,Q'⟩
  have atChart : C.chart i x=extChartAt CutModel p.val q.val := by
    change L (A.writtenDoubleChart i x)=_
    rw [(A.originalChartReadsSameCopyAndExactJoin.1 b p.val q qq).2]
    exact (W.native p.val q qq).2
  have tran := (C.true_transition_reads_the_same_point i i x oc oc).2
  let J := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i i) (C.chart i x))
  have jaux := C.true_stationary_overlap_blocks i i i x oc oc oc
  have J1 : J=1 := jaux.1.trans jaux.2.1
  have hx : F.cut k (C.chart (F.home k) x)=0 :=
    F.cutOriginal k rfl x xx
  refine ⟨k,rfl,xx,by trivial,hx,?_⟩
  intro s S
  change J.transpose*c30rGSharpFromOriginal D Q p.val s
    (actualAxisRepack.symm (0,C.trueTransition i i (C.chart i x)))*J=_
  rw [tran,atChart,J1,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

end C30RTod5PhysicalEndModelsForTheSameRadialRoster

/-- Section 7.2's actual rounded physical angular data generate the
same faithful uncut original registration on two copies. No
independently written model matrices, model inverse signs, or
model cocycle have to be supplied. The future section solver can
use the W chosen by this theorem with the same original centers. -/
theorem C30RTod5IntrinsicCapFieldsOnTheActualRoster.originalGraphRoomsOfTheSameGeneratedFilling
    {D : RestActualOriginalPhysicalEndReceipt H τ} {Q : ActualNormalizedErnstPotentials H}
    {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
    {L : (ℝ×E)≃L[ℝ]SpaceModel} {S₀ : Set ℝ}
    {R : C30RTod5ActualSameTruncationShellRoster A L N}
    (P : C30RTod5IntrinsicCapFieldsOnTheActualRoster R S₀)
    (native : letI := H.actualOrbitChartedSpace; ∀ p x,x∈(A.core p).source→
      x.val∈(extChartAt CutModel p).source ∧ L (A.core p x)=(extChartAt CutModel p) x.val)
    (enter : letI := H.actualOrbitChartedSpace; ∀ p (x : K),0<d x→
      x.val∈(extChartAt CutModel p).source→x∈(A.core p).source)
    (time : M→ℝ) (ts : ContMDiffOn STModel RModel ∞ time H.outside)
    (tr : ∀ t q,time (D.product (t,q)).val=t)
    (tf : ∀ (q : H.actualOutsideOpen) v,FutureCausal H.g H.timeDirection q.val v→
      0<actualStationaryRealTangent (mfderiv STModel RModel time q.val v))
    (one : (1:ℝ)∈S₀) (band : S₀⊆Icc (0:ℝ) 1)
    (norm : ∀ s∈S₀,s=1 ∨ ∀ q : K,c30rOriginalF H (D.product (0,q.val)).val<1)
    (price : ∀ l (q : K),q∈R.side l→R.lo l/2<d q→d q<R.hiOpen l→∀ s∈S₀,
      let f := c30rOriginalF H (D.product (0,q.val)).val
      let b := c30rTod5OriginalTrueOrbitInverseClock D q.val
      s=1 ∨
        ((∃ lambdaMax : ℝ,c30rSourceLambda s≤lambdaMax ∧ lambdaMax<1 ∧
          1-(1-lambdaMax)^2/4≤f ∧ b≤ -1+(1-lambdaMax)^2/4) ∨
        (∃ C : ℝ,0≤C ∧ -C≤f ∧ b≤ -(3+C))))
    (oldDefault : Bool×C30RBase H) (terminalDefault : T) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    ∃ C : ActualSpatialMetricAtlas (ActualFillingDouble d),
    ∃ F : C30RTod5ActualSameFillingSharpFamily C,
      (∀ p i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 i j)
        (S₀×ˢ(C.chart p).target)) ∧
      (∀ s∈S₀,∀ p y,y∈(C.chart p).target→∃ L' : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (L' u) (L' v)) ∧
      ∀ (p q : K),p∉R.baseClosed→q∉R.baseClosed→q.val∈(extChartAt CutModel p.val).source→
        ∀ b : Bool,
          let x := actualFillingDoubleIncl d b p
          let r := actualFillingDoubleIncl d b q
          let y := (extChartAt CutModel p.val) q.val
          r∈(C.chart x).source ∧ C.chart x r=y ∧
          ∀ s∈S₀,∀ t : ℝ,F.G s x y=c30rGSharpFromOriginal D Q p.val s (actualAxisRepack.symm (t,y)) :=
  C30RTod5PhysicalEndModelsForTheSameRadialRoster.originalGraphRoomsArePartOfTheActualConstructedPhysicalFilling
    (P.toOriginalEndModelBook D Q native enter time ts tr tf one band norm price) oldDefault terminalDefault

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.originalGraphRoomsArePartOfTheActualConstructedPhysicalFilling
#print axioms EMClassification.Tod4.C30RTod5IntrinsicCapFieldsOnTheActualRoster.originalGraphRoomsOfTheSameGeneratedFilling
