import C30RTod5TheActualSignedEndSwitchesAndCapsGiveOnePhysicalFillingR3
import C30RTod5TheGenuineSharpFillingKeepsEachPrescribedOriginalCenterR4
import C30RSeatHorizontalSourceClock
import C30RSeatHorizontalPhysicalExhaustion

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinWeak
open scoped Topology Manifold ContDiff
noncomputable section

variable {B I J L : Type*} [TopologicalSpace B] {d : B→ℝ}
variable {C : ActualPhysicalDoubleChartCover d I SpaceModel} {S : Set ℝ}

/-- In the chart chosen by a physical piece itself, its charted tensor
is literally its written tensor. The stationary block is the true
same-chart derivative on the same open domain, not an independent
matrix or a change of the original time units. -/
theorem C30RTod5PhysicalRawAndModelSource.trueTensorInItsOwnHome
    (W : C30RTod5PhysicalRawAndModelSource C S J L)
    (k : J) (s : ℝ) (p : ActualFillingDouble d) (H : p∈W.room k) :
    let j := W.home k
    let y := C.chart j p
    W.signedPhysicalSeed.wholeGenuineFamily.tensor k s j y=W.tensor k s y := by
  intro j y
  have P : p∈(C.chart j).source := W.atHome k H
  have eq : C.trueTransition j j y=y := (C.true_transition_reads_the_same_point j j p P P).2
  have one : actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition j j) y)=1 := by
    unfold actualSpatialJacobian
    rw [C.true_transition_derivative_identity j p P]
    have id' : actualSpatialTransferMatrix (ContinuousLinearMap.id ℝ SpaceModel)=1 := by
      ext i l
      rw [actual_spatial_transfer_axis,ContinuousLinearMap.id_apply]
      change (if l=i then (1:ℝ) else 0)=_
      simp [Matrix.one_apply,eq_comm]
    rw [id',actualFilling_stationary_block_one]
  change
    (actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition j j) y)).transpose *
      W.tensor k s (C.trueTransition j j y) *
      (actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition j j) y))=_
  rw [eq,one,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}

/-- The exact unchanged part inside each actual filled double is read
in its own original centered chart, on both signs and at every
original stationary time. The input registers only the physical
unchanged primitive coefficient at the zero-time read. This proves
the registration needed for cofinal weak equations, while retaining
the joint sharp family and its own actual Lorentz frames. -/
theorem c30rTod5_the_same_physical_filling_witnesses_the_actual_centered_graph_registration_on_both_copies
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    {K : Set (C30RBase H)} {a : K→ℝ} {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A₀ : ActualFillingOriginalInteriorAndTerminalCharts a (C30RBase H) T E)
    (P : (ℝ×E)≃L[ℝ]SpaceModel)
    (W : C30RTod5PhysicalRawAndModelSource (A₀.closedWrittenDoubleCover.repackNative P) S J L)
    (R : Set K) (Rpos : ∀ p∈R,0<a p)
    (native : letI := H.actualOrbitChartedSpace
      ∀ p x,x∈(A₀.core p).source→
        x.val∈(extChartAt CutModel p).source ∧ P (A₀.core p x)=(extChartAt CutModel p) x.val)
    (enter : letI := H.actualOrbitChartedSpace
      ∀ p (x : K),0<a x→x.val∈(extChartAt CutModel p).source→x∈(A₀.core p).source)
    (register :
      letI := H.actualOrbitChartedSpace
      let C := A₀.closedWrittenDoubleCover.repackNative P
      ∀ (p q : K),p∈R→q∈R→q.val∈(extChartAt CutModel p.val).source→
        ∀ b : Bool,∃ k : J,
          let r := actualFillingDoubleIncl a b q
          let i : ActualFillingWrittenDoubleIndex (C30RBase H) T := .inl (b,p.val)
          W.home k=i ∧ r∈W.room k ∧ (W.kind k).hasRaw ∧
          W.cut k (C.chart (W.home k) r)=0 ∧
          ∀ s∈S,W.G k s (C.chart (W.home k) r)=
            c30rGSharpFromOriginal D Q p.val s
              (actualAxisRepack.symm (0,(extChartAt CutModel p.val) q.val))) :
    letI := H.actualOrbitChartedSpace
    ∃ A : ActualSpatialMetricAtlas (ActualFillingDouble a),
    ∃ F : C30RTod5ActualSameFillingSharpFamily A,
      (∀ p i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 i j)
        (S×ˢ(A.chart p).target)) ∧
      (∀ s∈S,∀ p y,y∈(A.chart p).target→∃ L' : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (F.G s p y) u v=graphMinkowskiPair (L' u) (L' v)) ∧
      ∀ (p q : K),p∈R→q∈R→q.val∈(extChartAt CutModel p.val).source→
        ∀ b : Bool,
          let x := actualFillingDoubleIncl a b p
          let r := actualFillingDoubleIncl a b q
          let y := (extChartAt CutModel p.val) q.val
          r∈(A.chart x).source ∧ A.chart x r=y ∧
          ∀ s∈S,∀ t : ℝ,F.G s x y=
            c30rGSharpFromOriginal D Q p.val s (actualAxisRepack.symm (t,y)) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  let C := A₀.closedWrittenDoubleCover.repackNative P
  have home (p : K) (hp : 0<a p) : p∈(A₀.core p.val).source :=
    enter p.val p hp (mem_extChartAt_source p.val)
  obtain ⟨j,jp,jR⟩ :=
    c30rTod5_the_true_signed_filling_provides_one_center_selection_preserving_both_original_copies A₀ P home
  let Z := W.signedPhysicalSeed.wholeGenuineFamily
  let A := ((Z.originalReferenceBookWithin W.s1).asPrescribedStationaryCoordinateBook j jp).ownSpatialAtlas
  obtain ⟨F,Cj,sm,_,fr,pc⟩ := Z.genuineSharpOnTheSamePrescribedNativeCharts W.s1 j jp
  refine ⟨A,F,sm,fr,?_⟩
  intro p q pR qR eQ b x r y
  let i : ActualFillingWrittenDoubleIndex (C30RBase H) T := .inl (b,p.val)
  have sourceQ : q∈(A₀.core p.val).source := enter p.val q (Rpos q qR) eQ
  have B := A₀.originalChartReadsSameCopyAndExactJoin.1 b p.val q sourceQ
  have iR : r∈(C.chart i).source := by
    change r∈(A₀.closedWrittenDoubleCover.repackNativeChart P i).source
    rw [A₀.closedWrittenDoubleCover.repackNativeChart_source P i]
    exact B.1
  have iY : C.chart i r=y := by
    change P (A₀.writtenDoubleChart i r)=_
    rw [B.2]
    exact (native p.val q sourceQ).2
  have e : j x=i := jR p b (Rpos p pR)
  have c : A.chart x=C.chart i := (Cj x).trans (congrArg C.chart e)
  have aR : r∈(A.chart x).source := c.symm ▸ iR
  have aY : A.chart x r=y := by rw [c,iY]
  have Y : y∈(A.chart x).target := aY ▸ (A.chart x).map_source aR
  have rev : (A.chart x).symm y=r := by rw [←aY,(A.chart x).left_inv aR]
  obtain ⟨k,kh,kR,kG,kZ,kread⟩ := register p q pR qR eQ b
  have yH : C.chart (W.home k) r=y := by rw [kh,iY]
  refine ⟨aR,aY,?_⟩
  intro s ss t
  have rr : (A.chart x).symm y∈Z.region k := by rw [rev]; exact kR
  have l := pc s ss k x y Y rr
  have l' : F.G s x y=Z.tensor k s (W.home k) (C.chart (W.home k) r) := by
    calc
      F.G s x y=Z.tensor k s (j x) y := l
      _=Z.tensor k s (W.home k) (C.chart (W.home k) r) := by
        have J : j x=W.home k := e.trans (show i=W.home k from kh.symm)
        exact congrArg₂ (Z.tensor k s) J yH.symm
  rw [l',W.trueTensorInItsOwnHome k s r kR,
    (W.physicalRawAndModelEndpoints k s ss r kR).1 kG kZ,kread s ss]
  have inside : c30rInsideSource H p.val (actualAxisRepack.symm (0,y)) := by
    change (actualAxisRepack (actualAxisRepack.symm (0,y))).2∈(extChartAt CutModel p.val).target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (extChartAt CutModel p.val).map_source eQ
  have time := (c30rTrueSourceScalarFlow D Q p.val _ inside t s).2
  have timeRead : actualAxisRepack.symm ((0:ℝ),y)+t • eAxis 0=actualAxisRepack.symm (t,y) := by
    apply actualAxisRepack.injective
    rw [actual_axisRepack_translate]
    simp only [ContinuousLinearEquiv.apply_symm_apply,zero_add]
  rw [timeRead] at time
  exact time.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5PhysicalRawAndModelSource.trueTensorInItsOwnHome
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_filling_witnesses_the_actual_centered_graph_registration_on_both_copies
