import C30RTod5TheActualFillingClockIsTemporalOnItsOwnRealEndBufferR2
import C30RTod5TheGenuineSharpFillingKeepsEachPrescribedOriginalCenterR4

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open C30RTod5ActualSameTruncationShellRoster
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {K : Set (C30RBase H)} {d : K→ℝ} {T E N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype N]
variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q : ActualNormalizedErnstPotentials H}
  {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L N} {S₀ : Set ℝ}

/-- The actual global old affine time is temporal on the entire filled
double at the original parameter. On the genuine compact pages it is
exactly the original matched temporal function; on the switch and cap
it comes from the actual physical tensors of that same band. No
positivity of 1-f, ADM mass, old maximal solution, or temporal field
for the family away from one is used. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualOriginalClockIsTemporalOnTheWholePhysicalDouble
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (old : Bool×C30RBase H) (terminal : T)
    (i : C30RTod5SignedFillIndex H T) (x : ActualFillingDouble d)
    (X : x∈((A.closedWrittenDoubleCover.repackNative L).chart i).source) :
    let C := A.closedWrittenDoubleCover.repackNative L
    (((W.actualWholePhysicalFill old terminal).actualTensor 1 i (C.chart i x))⁻¹) 0 0<0 := by
  intro C
  by_cases X₀ : x∈R.actualTemporalEndZone
  · exact W.actualClockInTheWholeRealTemporalBuffer old terminal 1 W.one i x X X₀
  obtain ⟨j,J⟩ := R.physicalRegions_cover_the_actual_double x
  cases j with
  | switch k a =>
    have e : x.val.2∈R.side (R.label k) ∧
        R.lo (R.label k)/2<d x.val.2 ∧ d x.val.2<R.hiOpen (R.label k) := J.2.2
    exact (X₀ (mem_iUnion.mpr ⟨R.label k,e.1,e.2.2⟩)).elim
  | cap k =>
    have e : x.val.2∈R.side (R.label k) ∧ d x.val.2<R.lo (R.label k) := J.2
    have r : d x.val.2<R.hiOpen (R.label k) :=
      e.2.trans ((R.loLtHi (R.label k)).trans (R.hiLtOpen (R.label k)))
    exact (X₀ (mem_iUnion.mpr ⟨R.label k,e.1,r⟩)).elim
  | original a =>
    let Z := (W.physicalRoomBook old terminal).physicalFilling
    let F := W.actualWholePhysicalFill old terminal
    let j : C30RTod5ActualFillRoomIndex (C30RBase H) T := .original a
    let k : C30RTod5SignedFillIndex H T := .inl a
    let y := C.chart i x
    let z := C.chart k x
    have J' : x∈Z.room j := J
    have K : x∈(C.chart k).source := J.1
    have raw : ((Z.G j 1 z)⁻¹) 0 0<0 := Z.rawOriginalClock j (by trivial) x J'
    have home : F.actualTensor 1 k z=Z.G j 1 z := by
      have e := Z.actual_physical_filling_reads_its_written_home 1 W.one j x J'
      exact e
    have neg : ((F.actualTensor 1 k z)⁻¹) 0 0<0 := home.symm ▸ raw
    let P := actualSpatialJacobian (C.trueTransition i k) y
    have E : F.actualTensor 1 i y=(actualFillingStationaryBlock P).transpose*
        F.actualTensor 1 k z*actualFillingStationaryBlock P :=
      F.glued_covariance W.one i k x ⟨X,K⟩
    have inv (m : C30RTod5SignedFillIndex H T) (M : x∈(C.chart m).source) :
        (F.actualTensor 1 m (C.chart m x)).det≠0 :=
      (F.physical_sign_and_frame W.one (i:=m) ((C.chart m).map_source M)).1.ne
    exact ((actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
      P _ _ (inv i X) (inv k K) E).1).trans_lt neg

/-- Register the old temporality directly with the actual selected native
filling charts and their original Lorentz frame. This is the initial
physical input for the old shift homotopy at parameter one. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualOriginalTemporalSharpSeedWithoutAnyLapseBound
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (old : Bool×C30RBase H) (terminal : T)
    (j : ActualFillingDouble d→C30RTod5SignedFillIndex H T)
    (J : ∀ p,p∈((A.closedWrittenDoubleCover.repackNative L).chart (j p)).source) :
    let C := A.closedWrittenDoubleCover.repackNative L
    let F₀ := W.actualWholePhysicalFill old terminal
    let A₀ := ((F₀.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j J).ownSpatialAtlas
    ∃ F : C30RTod5ActualSameFillingSharpFamily A₀,
      (∀ p,A₀.chart p=C.chart (j p)) ∧
      (∀ p y,F.G 1 p y=F₀.actualTensor 1 (j p) y) ∧
      (∀ p y,y∈(A₀.chart p).target→((F.G 1 p y)⁻¹) 0 0<0) ∧
      (∀ p y,y∈(A₀.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (F.G 1 p y) a b=graphMinkowskiPair (J a) (J b)) := by
  intro C F₀ A₀
  obtain ⟨F,cj,_,read,lor,_⟩ := F₀.genuineSharpOnTheSamePrescribedNativeCharts W.one j J
  have same (p : ActualFillingDouble d) (y : SpaceModel) :
      F.G 1 p y=F₀.actualTensor 1 (j p) y :=
    (F.nativeSharpReadsAllOriginalMetricSlots 1 0 p y).symm.trans (read 1 W.one p y 0)
  refine ⟨F,cj,same,?_,lor 1 W.one⟩
  intro p y Y
  let e := C.chart (j p)
  have Y' : y∈e.target := by
    change y∈(C.chart (j p)).target
    rw [←cj p]
    exact Y
  let x := e.symm y
  have h := W.actualOriginalClockIsTemporalOnTheWholePhysicalDouble old terminal (j p) x (e.map_target Y')
  change ((F₀.actualTensor 1 (j p) (e x))⁻¹) 0 0<0 at h
  rw [e.right_inv Y'] at h
  rw [same]
  exact h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualOriginalClockIsTemporalOnTheWholePhysicalDouble
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualOriginalTemporalSharpSeedWithoutAnyLapseBound
