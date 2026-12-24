import C30RTod5EveryLiteralOriginalCompactTubeEntersBothActualNativeFillingCopiesInAllItsOwnChartsR3
import C30RTod5TheOriginalStationaryReaderTakesItsPhysicalClockAndOrbitLegsBackThroughTheSameTrueMetricR3
import C30RTod5TheGeneratedPhysicalFillingAutomaticallyRetainsBothOriginalGraphSourcesR3
import C30RTod5TheSameOriginalADMPathPairCanBeReadInEveryRealChartOfItsPhysicalDoubleR4
import C30RTod5TheActualOriginalParameterMakesTheWholeSamePhysicalDoubleTemporalBeforeAnyMaximalSurfaceR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open C30RTod5ActualSameTruncationShellRoster
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {T E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q₀ : ActualNormalizedErnstPotentials H}
variable {K : Set (C30RBase H)} {d : C30RBase H→ℝ}
variable {A : ActualFillingOriginalInteriorAndTerminalCharts (fun q : K=>d q.val) (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I} {S : Set ℝ}

/-- The actual unchanged source of this same filled metric inherits
the entire original stationary room. No fixed future shape or
graph lapse is needed for the physical clock zero coordinate. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.originalMetricAtEachActualOldRoomAndEveryTime
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
    (old : Bool×C30RBase H) (terminal : T) (b : Bool)
    (p : C30RBase H) (q : K) (U : q∉R.baseClosed) :
    let _ : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    let C := A.closedWrittenDoubleCover.repackNative L
    let i : C30RTod5SignedFillIndex H T := .inl (b,p)
    let P := actualFillingDoubleIncl (fun q : K=>d q.val) b q
    let e := extChartAt CutModel p
    q.val∈e.source→P∈(C.chart i).source ∧ (C.chart i) P=e q.val ∧
        ∀ s∈S,∀ t : ℝ,(W.actualWholePhysicalFill old terminal).actualTensor s i (C.chart i P)=
          c30rGSharpFromOriginal D Q₀ p s (actualAxisRepack.symm (t,e q.val)) := by
  intro inst C i P e X
  letI : ChartedSpace SpaceModel (C30RBase H) := inst
  have pos : 0<d q.val := C30RTod5PhysicalEndModelsForTheSameRadialRoster.genuineOldDistancePositive R q U
  have qi : q∈(A.core p).source := W.nativeEnter p q pos X
  let j : C30RTod5ActualFillRoomIndex (C30RBase H) T := .original (b,p)
  let B := (W.physicalRoomBook old terminal).physicalFilling
  let F := W.actualWholePhysicalFill old terminal
  have I : P∈(C.chart i).source := by
    change P∈(A.closedWrittenDoubleCover.repackNativeChart L i).source
    rw [A.closedWrittenDoubleCover.repackNativeChart_source L i]
    exact (A.originalChartReadsSameCopyAndExactJoin.1 b p q qi).1
  have Y : C.chart i P=e q.val := by
    change L (A.writtenDoubleChart i P)=e q.val
    rw [(A.originalChartReadsSameCopyAndExactJoin.1 b p q qi).2]
    exact (W.native p q qi).2
  have J : P∈B.room j := ⟨I,U⟩
  let z := actualAxisRepack.symm ((0:ℝ),e q.val)
  have Z : c30rInsideSource H p z := by
    change (actualAxisRepack z).2∈e.target
    simp only [z,ContinuousLinearEquiv.apply_symm_apply]
    exact e.map_source X
  have D' := C.true_stationary_overlap_blocks i i i P I I I
  have one : actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i i) (C.chart i P))=1 :=
    D'.1.trans D'.2.1
  have eq := (C.true_transition_reads_the_same_point i i P I I).2
  refine ⟨I,Y,?_⟩
  intro s ss t
  let J₀ := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i i) (C.chart i P))
  have read₀ : F.actualTensor s i (C.chart i P)=B.tensor j s (C.chart i P) :=
    B.actual_physical_filling_reads_its_written_home s ss j P J
  have read : F.actualTensor s i (C.chart i P)=
    J₀.transpose*c30rGSharpFromOriginal D Q₀ p s
      (actualAxisRepack.symm (0,C.trueTransition i i (C.chart i P)))*J₀ := by
    rw [read₀]
    rfl
  have one' : J₀=1 := one
  rw [one',Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one,eq,Y] at read
  have tr : z+t • eAxis 0=actualAxisRepack.symm (t,e q.val) := by
    apply actualAxisRepack.injective
    rw [actual_axisRepack_translate]
    simp only [z,ContinuousLinearEquiv.apply_symm_apply,zero_add]
  have flow := (c30rTrueSourceScalarFlow D Q₀ p z Z t s).2
  rw [tr] at flow
  rw [Y]
  exact read.trans flow.symm

/-- Physical realization of the retained-copy premise of the old maximal
graph argument. The carrier and the normalized compact starting set are
still the ORIGINAL causal paths. The exact same matched original
time/orbit differential gives the full Lorentz pair in either physical
copy of the unaltered tube; no separately chosen causal velocities or
new frame are required. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualOldCarrierProducesEachRetainedPhysicalCopy
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q₀ A L R S)
    (dC : Continuous d) (old : Bool×C30RBase H) (terminal : T)
    (O : Set (C30RBase H)) (Oo : IsOpen O) (OK : O⊆K)
    (sameCore : ∀ q (X : q∈O),(⟨q,OK X⟩ : K)∉R.baseClosed)
    (z : SpaceModel) (zD : H.selectedEnd.ι z∈H.outside)
    (zO : H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩∈O)
    (calm : let q := H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
      let x := (D.product (0,q)).val
      H.g x (H.T x) (H.T x)<0)
    (a b : ℝ) (K₀ : Set H.outside) (C₀ : Set M) (CD : C₀⊆H.outside)
    (inside : ∀ (x : M) (X : x∈C₀),H.actualOrbitProjection ⟨x,CD X⟩∈O)
    (zero : ∀ x∈K₀,W.time x.val=0)
    (sign : Bool) :
    let X := ActualFillingDouble (fun q : K=>d q.val)
    let C := A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel X := C.sameChartedSpace (fun q : K=>d q.val)
    let F := W.actualWholePhysicalFill old terminal
    ∀ (A' : ActualSpatialMetricAtlas X) (D' : ActualFillingNativeADMAtlas A')
      (j : X→C30RTod5SignedFillIndex H T) (cj : ∀ p,A'.chart p=C.chart (j p))
      (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A'.chart p).symm (A'.chart p).target)
      (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A'.chart p) (A'.chart p).source)
      (Lor : ∀ p y,y∈(A'.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (D'.metricAt 0 p (actualFillingNativeADMRead p y)) u v=graphMinkowskiPair (J u) (J v))
      (time : ∀ p y,y∈(A'.chart p).target→((D'.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
      (cross : ∀ p y,y∈(A'.chart p).target→∀ i : Ix3,((D'.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0)
      (one : ∀ p y,y∈(A'.chart p).target→D'.metricAt 1 p (actualFillingNativeADMRead p y)=F.actualTensor 1 (j p) y),
      let α := c30rTod5ActualIntrinsicOldADMLapse A' D'
      let h := c30rTod5ActualIntrinsicOldADMSpatialMetric A' D'
      let Z := c30rTod5ActualIntrinsicOldADMShift A' D'
      ∃ P : OpenPartialHomeomorph (C30RBase H) X,
        P.source=O ∧ (∀ q (Q : q∈O),P q=actualFillingDoubleIncl (fun q : K=>d q.val) sign ⟨q,OK Q⟩) ∧
        let u := P (H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩)
        ∃ P' : C30RLead14RetainedPhysicalCopy H z a b C₀ K₀ α h Z u,
          P'.τ=W.time ∧ P'.q=c30rTod5OriginalRetainedProductPoint H P u := by
  classical
  intro X C inst F A' D' j cj he hq Lor time cross one α h Z
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  letI : ChartedSpace SpaceModel X := inst
  letI : IsManifold CutModel ∞ X := C.sameDoubleIsManifold (fun q : K=>d q.val)
  let q₀ := H.actualOrbitProjection ⟨H.selectedEnd.ι z,zD⟩
  have positive (q : C30RBase H) (Q : q∈O) : 0<d q :=
    C30RTod5PhysicalEndModelsForTheSameRadialRoster.genuineOldDistancePositive R ⟨q,OK Q⟩ (sameCore q Q)
  obtain ⟨P,PS,oldPoint,_,Psm,_,all⟩ :=
    c30rTod5_the_literal_unchanged_original_tube_is_smooth_in_both_signed_native_filling_copies
      K O Oo OK ⟨q₀,OK zO⟩ d dC positive A L W.nativeEnter W.native sign
  let ref := P q₀
  let Fq := c30rTod5OriginalRetainedProductPoint H P ref
  have read (x : H.actualOutsideOpen) : Fq x.val=P (H.actualOrbitProjection x) :=
    c30rTod5OriginalRetainedProductPoint_on_original_exterior H P ref x
  have incl (x : M) (D : x∈C₀) : H.actualOrbitProjection ⟨x,CD D⟩∈P.source := PS.symm ▸ inside x D
  letI : T2Space (C30RBase H) := H.actualOutsideOrbitT2
  have ADr := c30rTod5_the_same_actual_filled_ADM_pair_uses_each_prescribed_physical_room_and_its_true_tangent_columns
    C F 1 W.one A' D' j cj he hq Lor time cross one
  have room (q : C30RBase H) (Q : q∈O) :
      let i : C30RTod5SignedFillIndex H T := .inl (sign,q)
      let e := extChartAt CutModel q
      P q∈(C.chart i).source ∧ C.chart i (P q)=e q ∧
      ∀ t : ℝ,F.actualTensor 1 i (C.chart i (P q))=
        c30rGSharpFromOriginal D Q₀ q 1 (actualAxisRepack.symm (t,e q)) := by
    intro i e
    rw [oldPoint q Q]
    have h' := W.originalMetricAtEachActualOldRoomAndEveryTime old terminal sign q ⟨q,OK Q⟩
      (sameCore q Q) (mem_extChartAt_source q)
    exact ⟨h'.1,h'.2.1,h'.2.2 1 W.one⟩
  have wait : filledADMShiftPair (α ref) (h ref) (Z ref) 1 (1,0) (1,0)<0 := by
    let q := q₀
    let i : C30RTod5SignedFillIndex H T := .inl (sign,q)
    let z' := actualAxisRepack.symm ((0:ℝ),extChartAt CutModel q q)
    obtain ⟨P',_,raw⟩ := room q zO
    have Z' : c30rInsideSource H q z' := by
      change (actualAxisRepack z').2∈(extChartAt CutModel q).target
      simp only [z',ContinuousLinearEquiv.apply_symm_apply]
      exact (extChartAt CutModel q).map_source (mem_extChartAt_source q)
    have coord : actualAxisRepack.symm ((1:ℝ),(0:SpaceModel))=eAxis 0 := by
      apply actualAxisRepack.injective
      rw [ContinuousLinearEquiv.apply_symm_apply,actual_axisRepack_axis0]
    have E := ADr i ref P' ((1:ℝ),0) ((1:ℝ),0)
    let K₀ : SpaceModel→L[ℝ]SpaceModel := mfderiv CutModel (𝓘(ℝ,SpaceModel)) (C.chart i) ref
    have k₀ : K₀ (0:SpaceModel)=0 := map_zero K₀
    change filledADMShiftPair (α ref) (h ref) (Z ref) 1 (1,0) (1,0)=
      actualFillingPair4 (F.actualTensor 1 i (C.chart i ref))
        (actualAxisRepack.symm (1,K₀ 0)) (actualAxisRepack.symm (1,K₀ 0)) at E
    rw [k₀,coord,raw 0] at E
    have ev (M : Matrix Ix4 Ix4 ℝ) : actualFillingPair4 M (eAxis 0) (eAxis 0)=M 0 0 :=
      c30rTod5_true_written_pair_on_basis_columns M 0 0
    let w : TVec (c30rSourceRoom D q z') := mfderiv STModel STModel (c30rSourceRoom D q) z' (eAxis 0)
    have wT : w=H.T (c30rSourceRoom D q z') := c30rSourceClockIsOriginal D q z' Z'
    have g₀ := c30rEveryChartReadsSameSharpGlobalTensor D Q₀ q 1 z' Z' 0 0
    change c30rGSharpFromOriginal D Q₀ q 1 z' 0 0=
      c30rGlobalSharpTensor Q₀ 1 (c30rSourceRoom D q z') w w at g₀
    rw [c30rSharpIdentityAtOriginalParameter,wT] at g₀
    rw [E,ev,g₀]
    have same : c30rSourceRoom D q z'=(D.product (0,q)).val := by
      change (D.product ((actualAxisRepack z').1,(extChartAt CutModel q).symm (actualAxisRepack z').2)).val=_
      rw [show actualAxisRepack z'=(0,extChartAt CutModel q q) from actualAxisRepack.apply_symm_apply _,
        (extChartAt CutModel q).left_inv (mem_extChartAt_source q)]
    rw [same]
    exact calm
  refine ⟨P,PS,oldPoint,?_⟩
  apply c30rTod5_the_retained_original_product_inclusion_reads_the_real_timelike_path_tube
    H z zD a b C₀ CD K₀ W.time W.timeSmooth
    (fun x D v hv=>W.timeFuture ⟨x,D⟩ v ⟨hv.1.le,hv.2⟩)
    P Psm incl α h Z zero ?_ wait
  intro x Xδ v w
  let u : H.actualOutsideOpen := ⟨x,CD Xδ⟩
  let q := H.actualOrbitProjection u
  let e := extChartAt CutModel q
  let i : C30RTod5SignedFillIndex H T := .inl (sign,q)
  let c := C.chart i
  let z' := actualAxisRepack.symm (W.time x,e q)
  have qO : q∈O := inside x Xδ
  have qP : q∈P.source := PS.symm ▸ qO
  obtain ⟨I,_,real⟩ := room q qO
  have Fp : Fq x=P q := read u
  have cx : Fq x∈c.source := Fp.symm ▸ I
  have cs : c∈IsManifold.maximalAtlas CutModel ∞ X := IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨i,rfl⟩
  have Fqs : ContMDiffAt STModel CutModel ∞ Fq x := by
    have sm : ContMDiffAt STModel CutModel ∞ (P∘H.actualOrbitProjection) u :=
      (Psm.contMDiffAt (P.open_source.mem_nhds qP)).comp u H.actualOrbitProjection_smooth.contMDiffAt
    have e : (P∘H.actualOrbitProjection)=(fun r : H.actualOutsideOpen=>Fq r.val) :=
      funext fun r=>(read r).symm
    rw [e] at sm
    exact (contMDiffAt_subtype_iff (I:=STModel) (I':=CutModel) (U:=H.actualOutsideOpen) (f:=Fq)).mp sm
  have Fqd : MDifferentiableAt STModel CutModel Fq x := Fqs.mdifferentiableAt (by simp)
  have cD : MDifferentiableAt CutModel CutModel c (Fq x) :=
    (contMDiffAt_of_mem_maximalAtlas cs cx).mdifferentiableAt (by simp)
  have vD := cD.comp x Fqd
  have tD := ((W.timeSmooth.contMDiffAt (H.actualOutside_isOpen.mem_nhds u.property)).mdifferentiableAt (by simp))
  have qE : q∈e.source := mem_extChartAt_source q
  have Z' : c30rInsideSource H q z' := by
    change (actualAxisRepack z').2∈e.target
    simp only [z',ContinuousLinearEquiv.apply_symm_apply]
    exact e.map_source qE
  have xp : c30rSourceRoom D q z'=x := by
    have label : (D.product.symm u).2=q := by
      have h := D.orbit (D.product.symm u).1 (D.product.symm u).2
      rw [Prod.mk.eta,D.product.apply_symm_apply] at h
      exact h.symm
    have clock : (D.product.symm u).1=W.time x := by
      have h := W.timeRead (D.product.symm u).1 (D.product.symm u).2
      rw [Prod.mk.eta,D.product.apply_symm_apply] at h
      exact h.symm
    change (D.product ((actualAxisRepack z').1,e.symm (actualAxisRepack z').2)).val=x
    rw [show actualAxisRepack z'=(W.time x,e q) from actualAxisRepack.apply_symm_apply _,
      e.left_inv qE,←clock,←label,Prod.mk.eta,D.product.apply_symm_apply]
  let O' : Set (C30RBase H) := O∩e.source
  have O'o : IsOpen O' := Oo.inter (isOpen_extChartAt_source q)
  have native (y : H.actualOutsideOpen) (Y : H.actualOrbitProjection y∈O') :
      (c∘Fq) y.val=e (H.actualOrbitProjection y) := by
    have E := (all q (H.actualOrbitProjection y) Y.1 Y.2).2.1.eq_of_nhds
    change c (Fq y.val)=_
    rw [read y]
    exact E
  have back := c30rTod5_the_true_original_stationary_chart_reads_the_whole_metric_on_its_actual_inverse_clock_and_orbit_columns
    D Q₀ q z' Z' W.time W.timeRead (c∘Fq) O' O'o (by
      change e.symm (actualAxisRepack z').2∈O'
      rw [show actualAxisRepack z'=(W.time x,e q) from actualAxisRepack.apply_symm_apply _,e.left_inv qE]
      exact ⟨qO,qE⟩) native
  have metricEquality : ∀ v w : TVec x,
      actualFillingPair4 (c30rGSharpFromOriginal D Q₀ q 1 z')
        (actualAxisRepack.symm (actualStationaryRealTangent (mfderiv STModel RModel W.time x v),mfderiv STModel CutModel (c∘Fq) x v))
        (actualAxisRepack.symm (actualStationaryRealTangent (mfderiv STModel RModel W.time x w),mfderiv STModel CutModel (c∘Fq) x w))
        = H.g x v w := by
    rw [xp] at back
    exact (back tD vD).2
  let read (k : TVec x) := (actualStationaryRealTangent (mfderiv STModel RModel W.time x k),mfderiv STModel CutModel Fq x k)
  have rwV (k : TVec x) : mfderiv STModel CutModel (c∘Fq) x k=
      mfderiv CutModel CutModel c (Fq x) ((read k).2) :=
    mfderiv_comp_apply x cD Fqd k
  have same := ADr i (Fq x) cx (read v) (read w)
  dsimp only at same
  rw [←rwV v,←rwV w] at same
  change filledADMShiftPair (α (Fq x)) (h (Fq x)) (Z (Fq x)) 1 (read v) (read w)=_
  rw [same]
  have m : F.actualTensor 1 i (c (Fq x))=c30rGSharpFromOriginal D Q₀ q 1 z' := by
    rw [Fp]
    exact real (W.time x)
  rw [m]
  exact metricEquality v w

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.originalMetricAtEachActualOldRoomAndEveryTime
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualOldCarrierProducesEachRetainedPhysicalCopy
