import C30RTod5OneTrueFiniteCollarRosterCoversThePhysicalDoubleByOriginalSwitchAndCapRoomsR2
import C30RTod5TheOriginalEndClockAndKillingNormHaveTheirOwnExactOrbitScalarReadsR2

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

/-- The remaining physical end data needed from the original
classification geometry. The clock inequalities are exact scalar
statements on the original quotient. The models are on the actual
terminal angular charts, with their original same-end angular metric
and drift; no whole filling, no raw metric atlas, and no gluing
condition for a completed metric is an input here. -/
structure C30RTod5PhysicalEndModelsForTheSameRadialRoster
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (R : C30RTod5ActualSameTruncationShellRoster A L N) (S₀ : Set ℝ) where
  native : letI := H.actualOrbitChartedSpace; ∀ p x,x∈(A.core p).source→
    x.val∈(extChartAt CutModel p).source ∧ L (A.core p x)=(extChartAt CutModel p) x.val
  nativeEnter : letI := H.actualOrbitChartedSpace; ∀ p (x : K),0<d x→
    x.val∈(extChartAt CutModel p).source→x∈(A.core p).source
  time : M→ℝ
  timeSmooth : ContMDiffOn STModel RModel ∞ time H.outside
  timeRead : ∀ t q,time (D.product (t,q)).val=t
  timeFuture : ∀ (q : H.actualOutsideOpen) v,FutureCausal H.g H.timeDirection q.val v→
    0<actualStationaryRealTangent (mfderiv STModel RModel time q.val v)
  one : (1:ℝ)∈S₀
  band : S₀⊆Icc (0:ℝ) 1
  norm : ∀ s∈S₀,s=1 ∨ ∀ q : K,c30rOriginalF H (D.product (0,q.val)).val<1
  endClock : ∀ l (q : K),q∈R.side l→R.lo l/2<d q→d q<R.hiOpen l→∀ s∈S₀,
    let f := c30rOriginalF H (D.product (0,q.val)).val
    let b := c30rTod5OriginalTrueOrbitInverseClock D q.val
    s=1 ∨
      ((∃ lamTop : ℝ,c30rSourceLambda s≤lamTop ∧ lamTop<1 ∧
        1-(1-lamTop)^2/4≤f ∧ b≤ -1+(1-lamTop)^2/4) ∨
      (∃ C : ℝ,0≤C ∧ -C≤f ∧ b≤ -(3+C)))
  model : T→ℝ→SpaceModel→Matrix Ix4 Ix4 ℝ
  modelSmooth : ∀ j a b,
    let C := A.closedWrittenDoubleCover.repackNative L
    ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>model j z.1 z.2 a b)
      (S₀×ˢ(C.chart (.inr j)).target)
  modelTemporal : ∀ j s,s∈S₀→∀ x : ActualFillingDouble d,
    let C := A.closedWrittenDoubleCover.repackNative L
    x∈(C.chart (.inr j)).source→x.val.2∈R.side (R.label j)→
    C30RTod5WrittenTemporalTensor (model j s (C.chart (.inr j) x))
  angular : ∀ j k,R.label j=R.label k→∀ s∈S₀,∀ x : ActualFillingDouble d,
    let C := A.closedWrittenDoubleCover.repackNative L
    let y := C.chart (.inr j) x
    let z := C.chart (.inr k) x
    x∈(C.chart (.inr j)).source→x∈(C.chart (.inr k)).source→
    x.val.2∈R.side (R.label j)→
    ∃ φ : E→E,
      (∀ u∈(A.terminal j).source∩(A.terminal k).source,(A.terminal k u).2=φ (A.terminal j u).2) ∧
      ∃ (a r : ℝ) (γ γ' : E→L[ℝ]E→L[ℝ]ℝ) (Z Z' : E),
        let P := fderiv ℝ φ (L.symm y).2
        (∀ u v,γ' (P u) (P v)=γ u v) ∧ P Z=Z' ∧
        (∀ u v,actualFillingPair4 (model j s y) u v=c30rTod5StationaryPhysicalCappedTube a r γ Z
          (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v)) ∧
        (∀ u v,actualFillingPair4 (model k s z) u v=c30rTod5StationaryPhysicalCappedTube a r γ' Z'
          (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v))

namespace C30RTod5PhysicalEndModelsForTheSameRadialRoster
open C30RTod5ActualSameTruncationShellRoster

variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q : ActualNormalizedErnstPotentials H}
  {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {S₀ : Set ℝ}
  {R : C30RTod5ActualSameTruncationShellRoster A L N}

theorem oldChartReads (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (a : Bool×C30RBase H) (x : ActualFillingDouble d) :
    let C := A.closedWrittenDoubleCover.repackNative L
    x∈(C.chart (.inl a)).source→
    let z := actualAxisRepack.symm (0,C.chart (.inl a) x)
    c30rSourceRoom D a.2 z=(D.product (0,x.val.2.val)).val ∧
      ((c30rSourceMetric D a.2 z)⁻¹) 0 0=c30rTod5OriginalTrueOrbitInverseClock D x.val.2.val := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  intro C X z
  have y : x∈(A.writtenDoubleChart (.inl a)).source := by
    change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl a)).source at X
    rwa [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl a)] at X
  have xy := W.native a.2 x.val.2 y.1
  have eq : z=c30rTod5OriginalLiftAt H a.2 x.val.2.val 0 := by
    change actualAxisRepack.symm (0,L (A.core a.2 x.val.2))=
      actualAxisRepack.symm (0,extChartAt CutModel a.2 x.val.2.val)
    rw [xy.2]
  rw [eq]
  exact (c30rTod5_the_original_matched_end_clock_prices_are_real_orbit_scalars_in_all_original_rooms
    D Q a.2 x.val.2.val 0 xy.1).2

/-- The actual old core, true switch and cap rooms are now generated
from one genuine finite disjoint shell roster. All original labels,
the real stationary clock and the specified model of each end are
retained. Either fallback index is used only in an inactive field of
the other type of room. There are no artificial partitions of the
original end coordinate or physically detached compact solution. -/
def physicalRoomBook
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (oldDefault : Bool×C30RBase H) (terminalDefault : T) :
    C30RTod5ActualOneFillFromItsTrueRawAndAngularData D Q A L S₀
      (C30RTod5ActualFillRoomIndex (C30RBase H) T) N where
  room := R.physicalRoom
  openRoom := R.physicalRoom_open
  home := physicalHome
  atHome := R.physicalRoom_home
  cover := R.physicalRegions_cover_the_actual_double
  kind := R.physicalKind
  old := oldHome oldDefault
  oldInside := R.physicalRoom_old oldDefault
  terminal := terminalHome terminalDefault
  actualTerminal j l h := (R.physicalRoom_terminal terminalDefault j l h).1
  native := W.native
  origTime := W.time
  origSmooth := W.timeSmooth
  origRead := W.timeRead
  origFuture := W.timeFuture
  one := W.one
  band := W.band
  oldParameter j h s S x X := by
    rcases W.norm s S with a|a
    · exact Or.inl a
    · have r := W.oldChartReads (oldHome oldDefault j) x (R.physicalRoom_old oldDefault j h X)
      exact Or.inr (r.1.symm ▸ a x.val.2)
  shellPrice j l sw s S x X := by
    cases j with
    | original a => cases sw
    | cap j => cases sw
    | switch j a =>
      have lab : R.label j=l := ActualC30RNativeFillKind.switch.inj sw
      have v := W.oldChartReads a x X.2.1
      rcases W.endClock (R.label j) x.val.2 X.2.2.1 X.2.2.2.1 X.2.2.2.2 s S with h|h
      · exact Or.inl h
      · rcases W.norm s S with e|e
        · exact Or.inl e
        · refine Or.inr ⟨v.1.symm ▸ e x.val.2,?_⟩
          simpa only [oldHome,v.1,v.2] using h
  side := R.side
  sideDisjoint := R.sideDisjoint
  lo := R.lo
  hi := R.hi
  loPositive := R.loPositive
  properBand := R.loLtHi
  sameSideRoom j l h := (R.physicalRoom_terminal terminalDefault j l h).2
  originalFar := R.originalRoom_past_switch
  capPlateau := R.capRoom_inside_plateau
  model j := W.model (terminalHome terminalDefault j)
  modelSmooth j l h a b := by
    let C := A.closedWrittenDoubleCover.repackNative L
    let j' := terminalHome terminalDefault j
    have e := (R.physicalRoom_terminal terminalDefault j l h).1
    rw [e]
    exact (W.modelSmooth j' a b).mono (fun z Z=>⟨Z.1,by
      obtain ⟨x,X,hx⟩ := Z.2
      rw [←hx]
      apply (C.chart (.inr j')).map_source
      rw [←e]
      exact R.physicalRoom_home j X⟩)
  modelTemporal j l h s S x X := by
    let C := A.closedWrittenDoubleCover.repackNative L
    let j' := terminalHome terminalDefault j
    have r := R.physicalRoom_terminal terminalDefault j l h
    rw [r.1]
    have e : R.label j'=l := by
      change R.label (terminalHome terminalDefault j)=l
      cases j <;> simp_all [physicalKind,terminalHome,ActualC30RNativeFillKind.modelLabel]
    exact W.modelTemporal j' s S x (r.1 ▸ R.physicalRoom_home j X)
      (e.symm ▸ r.2 x X)
  angular j k l a b s S x X := by
    let j' := terminalHome terminalDefault j
    let k' := terminalHome terminalDefault k
    have r := R.physicalRoom_terminal terminalDefault j l a
    have r' := R.physicalRoom_terminal terminalDefault k l b
    have lab (u : C30RTod5ActualFillRoomIndex (C30RBase H) T)
        (e : (R.physicalKind u).modelLabel=some l) : R.label (terminalHome terminalDefault u)=l := by
      cases u <;> simp_all [physicalKind,terminalHome,ActualC30RNativeFillKind.modelLabel]
    have result := W.angular j' k' ((lab j a).trans (lab k b).symm) s S x
      (r.1 ▸ R.physicalRoom_home j X.1) (r'.1 ▸ R.physicalRoom_home k X.2) ((lab j a).symm ▸ r.2 x X.1)
    simpa only [r.1,r'.1] using result

/-- Export the very same actual filled family with the original
stationary native chart cocycle. All curvature identities remain
on its unchanged region; the filled collars are genuine comparison
models, not substituted original electrovac regions. -/
def actualWholePhysicalFill
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (oldDefault : Bool×C30RBase H) (terminalDefault : T) :=
  (W.physicalRoomBook oldDefault terminalDefault).physicalFilling.signedPhysicalSeed.wholeGenuineFamily

end C30RTod5PhysicalEndModelsForTheSameRadialRoster
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.oldChartReads
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualWholePhysicalFill
