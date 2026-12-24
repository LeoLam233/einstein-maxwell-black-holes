import C30RTod5TheTrueOriginalEndClockAutomaticallyMakesItsOwnAnnularSharpTensorTemporalR4
import C30RTod5TheGenuineSignedTerminalChangeCarriesItsOwnPhysicalCappedTubeR2
import C30RTod5TheSamePhysicalFillingRetainsBothOriginalChartsAndAllStationaryTimesR4
import C30RTod5TheSameTrueRadialCutoffsReadAllPhysicalAnnuliAndBothSignedCopies

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {K : Set (C30RBase H)} {d : K→ℝ} {T E J Lbl : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each raw patch has an original quotient chart to read, and each
model patch has a terminal chart of its own actual end. A single
physical real cutoff is read by each inverse chart. The only
cross-patch model input is the intrinsic angular metric and the
full drift of the same end on its true angular overlap. There is
no raw-metric or model-matrix overlap assumption. -/
structure C30RTod5ActualOneFillFromItsTrueRawAndAngularData
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E)
    (L : (ℝ×E)≃L[ℝ]SpaceModel) (S₀ : Set ℝ) (J Lbl : Type*) [Fintype Lbl] where
  room : J→Set (ActualFillingDouble d)
  openRoom : ∀ j,IsOpen (room j)
  home : J→C30RTod5SignedFillIndex H T
  atHome : ∀ j,room j⊆((A.closedWrittenDoubleCover.repackNative L).chart (home j)).source
  cover : ∀ x,∃ j,x∈room j
  kind : J→ActualC30RNativeFillKind Lbl
  old : J→Bool×C30RBase H
  oldInside : ∀ j,(kind j).hasRaw→
    room j⊆((A.closedWrittenDoubleCover.repackNative L).chart (.inl (old j))).source
  terminal : J→T
  actualTerminal : ∀ j l,(kind j).modelLabel=some l→home j=.inr (terminal j)
  native : letI := H.actualOrbitChartedSpace; ∀ p x,x∈(A.core p).source→
    x.val∈(extChartAt CutModel p).source ∧ L (A.core p x)=(extChartAt CutModel p) x.val
  origTime : M→ℝ
  origSmooth : ContMDiffOn STModel RModel ∞ origTime H.outside
  origRead : ∀ a p,origTime (D.product (a,p)).val=a
  origFuture : ∀ (p : H.actualOutsideOpen) v,FutureCausal H.g H.timeDirection p.val v→
    0<actualStationaryRealTangent (mfderiv STModel RModel origTime p.val v)
  one : (1:ℝ)∈S₀
  band : S₀⊆Icc (0:ℝ) 1
  oldParameter : ∀ j,(kind j).hasRaw→∀ s∈S₀,∀ x∈room j,
    let C := A.closedWrittenDoubleCover.repackNative L
    let z := actualAxisRepack.symm (0,C.chart (.inl (old j)) x)
    s=1 ∨ c30rOriginalF H (c30rSourceRoom D (old j).2 z)<1
  shellPrice : ∀ j l,kind j=.switch l→∀ s∈S₀,∀ x∈room j,
    let C := A.closedWrittenDoubleCover.repackNative L
    let z := actualAxisRepack.symm (0,C.chart (.inl (old j)) x)
    let f := c30rOriginalF H (c30rSourceRoom D (old j).2 z)
    let b := ((c30rSourceMetric D (old j).2 z)⁻¹) 0 0
    s=1 ∨ f<1 ∧
      ((∃ lamTop : ℝ,c30rSourceLambda s≤lamTop ∧ lamTop<1 ∧
        1-(1-lamTop)^2/4≤f ∧ b≤ -1+(1-lamTop)^2/4) ∨
      (∃ C : ℝ,0≤C ∧ -C≤f ∧ b≤ -(3+C)))
  side : Lbl→Set K
  sideDisjoint : Pairwise (fun j k=>Disjoint (side j) (side k))
  lo : Lbl→ℝ
  hi : Lbl→ℝ
  loPositive : ∀ l,0<lo l
  properBand : ∀ l,lo l<hi l
  sameSideRoom : ∀ j l,(kind j).modelLabel=some l→∀ x∈room j,x.val.2∈side l
  originalFar : ∀ j,kind j=.original→∀ x∈room j,∀ l,x.val.2∈side l→hi l≤d x.val.2
  capPlateau : ∀ j l,kind j=.cap l→∀ x∈room j,d x.val.2≤lo l
  model : J→ℝ→SpaceModel→Matrix Ix4 Ix4 ℝ
  modelSmooth : ∀ j l,(kind j).modelLabel=some l→∀ a b,
    let C := A.closedWrittenDoubleCover.repackNative L
    ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>model j z.1 z.2 a b) (S₀×ˢ(C.chart (home j) '' room j))
  modelTemporal : ∀ j l,(kind j).modelLabel=some l→∀ s∈S₀,∀ x∈room j,
    C30RTod5WrittenTemporalTensor (model j s ((A.closedWrittenDoubleCover.repackNative L).chart (home j) x))
  angular : ∀ j k l,(kind j).modelLabel=some l→(kind k).modelLabel=some l→∀ s∈S₀,∀ x∈room j∩room k,
    let C := A.closedWrittenDoubleCover.repackNative L
    let y := C.chart (home j) x
    let z := C.chart (home k) x
    ∃ φ : E→E,
      (∀ u∈(A.terminal (terminal j)).source∩(A.terminal (terminal k)).source,
        (A.terminal (terminal k) u).2=φ (A.terminal (terminal j) u).2) ∧
      ∃ (a r : ℝ) (γ γ' : E→L[ℝ]E→L[ℝ]ℝ) (Z Z' : E),
        let P := fderiv ℝ φ (L.symm y).2
        (∀ u v,γ' (P u) (P v)=γ u v) ∧ P Z=Z' ∧
        (∀ u v,actualFillingPair4 (model j s y) u v=c30rTod5StationaryPhysicalCappedTube a r γ Z
          (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v)) ∧
        (∀ u v,actualFillingPair4 (model k s z) u v=c30rTod5StationaryPhysicalCappedTube a r γ' Z'
          (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v))

variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q : ActualNormalizedErnstPotentials H}
  {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {S₀ : Set ℝ} [Fintype Lbl]

namespace C30RTod5ActualOneFillFromItsTrueRawAndAngularData

def trueCutoff (W : C30RTod5ActualOneFillFromItsTrueRawAndAngularData D Q A L S₀ J Lbl) :
    ActualFillingDouble d→ℝ := c30rTod5ActualFiniteLabelRadialCutoff W.side W.lo W.hi

theorem trueCutoff_reads_same_label
    (W : C30RTod5ActualOneFillFromItsTrueRawAndAngularData D Q A L S₀ J Lbl)
    (x : ActualFillingDouble d) (l : Lbl) (X : x.val.2∈W.side l) :
    W.trueCutoff x=c30rTod5ActualRadialFillCutoff (W.lo l) (W.hi l) (d x.val.2) :=
  c30rTod5_actual_end_cutoff_reads_the_same_radius_of_its_unique_physical_label
    W.side W.lo W.hi W.sideDisjoint x l X

/-- Source chamber membership needs no fitted matrix or nonvanishing
lapse premise. For s=1 the own denominators are identically one;
for the genuine second stage the original f<1 and parameter range
give all positive raw denominators. The original source membership
is read from the actual real old chart inside this same filling. -/
theorem oldPrice (W : C30RTod5ActualOneFillFromItsTrueRawAndAngularData D Q A L S₀ J Lbl)
    (j : J) (r : (W.kind j).hasRaw) (s : ℝ) (S : s∈S₀) (x : ActualFillingDouble d) (X : x∈W.room j) :
    let C := A.closedWrittenDoubleCover.repackNative L
    let z := actualAxisRepack.symm (0,C.chart (.inl (W.old j)) x)
    (s,z)∈c30rTod5ActualOpenRawSharpRoom D Q (W.old j).2 := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  intro C z
  let i : C30RTod5SignedFillIndex H T := .inl (W.old j)
  have U : x∈(A.writtenDoubleChart i).source := by
    have G := W.oldInside j r X
    change x∈(A.closedWrittenDoubleCover.repackNativeChart L i).source at G
    rwa [A.closedWrittenDoubleCover.repackNativeChart_source L i] at G
  have R := W.native (W.old j).2 x.val.2 U.1
  have Z : c30rInsideSource H (W.old j).2 z := by
    change (actualAxisRepack (actualAxisRepack.symm (0,C.chart i x))).2∈
      (extChartAt CutModel (W.old j).2).target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change L (A.core (W.old j).2 x.val.2)∈(extChartAt CutModel (W.old j).2).target
    rw [R.2]
    exact (extChartAt CutModel (W.old j).2).map_source R.1
  rcases W.oldParameter j r s S x X with f|f
  · subst s
    exact ⟨Z,by norm_num,by simp [c30rDataDen,c30rSourceLambda],by simp [c30rDataRealD]⟩
  · exact (c30rTod5_the_original_sharp_end_reads_its_own_exact_inverse_time_correction
      D Q (W.old j).2 z Z s (W.band S) f).2.1

/-- This is the original physical filling construction, not an
additional independent stationary metric. Every unchanged tensor
and every genuine end blend is produced in its own actual chart,
and the single cutoff is pulled back from the actual double. -/
def physicalFilling (W : C30RTod5ActualOneFillFromItsTrueRawAndAngularData D Q A L S₀ J Lbl) :
    C30RTod5PhysicalRawAndModelSource (A.closedWrittenDoubleCover.repackNative L) S₀ J Lbl where
  room := W.room
  openRoom := W.openRoom
  home := W.home
  atHome := W.atHome
  cover := W.cover
  kind := W.kind
  G := fun j=>c30rTod5RawFromOneActualOriginalHome D Q (A.closedWrittenDoubleCover.repackNative L)
    (W.home j) (W.old j).1 (W.old j).2
  M := W.model
  cut := fun j=>W.trueCutoff ∘ ((A.closedWrittenDoubleCover.repackNative L).chart (W.home j)).symm
  s1 := W.one
  rawSmooth j has a b := by
    let C := A.closedWrittenDoubleCover.repackNative L
    let i := W.home j
    let k : C30RTod5SignedFillIndex H T := .inl (W.old j)
    let Y := C.chart i '' W.room j
    have old : Y⊆C.trueTransitionDomain i k := by
      rintro _ ⟨x,X,rfl⟩
      exact (C.true_transition_reads_the_same_point i k x (W.atHome j X) (W.oldInside j has X)).1
    refine c30rTod5_the_same_original_switch_tensor_is_jointly_smooth_in_its_actual_signed_coordinates
      D Q C i (W.old j).1 (W.old j).2 S₀ Y old ?_ a b
    intro s S y yY
    obtain ⟨x,X,rfl⟩ := yY
    rw [(C.true_transition_reads_the_same_point i k x (W.atHome j X) (W.oldInside j has X)).2]
    exact W.oldPrice j has s S x X
  modelSmooth := W.modelSmooth
  rawFrame j has s S x X := by
    let C := A.closedWrittenDoubleCover.repackNative L
    let i : C30RTod5SignedFillIndex H T := W.home j
    let p : C30RBase H := (W.old j).2
    let b : Bool := (W.old j).1
    let z := actualAxisRepack.symm (0,C.chart (.inl (b,p)) x)
    have I : x∈(C.chart i).source := W.atHome j X
    have O : x∈(C.chart (.inl (b,p))).source := W.oldInside j has X
    have NN : (s,z)∈c30rTod5ActualOpenRawSharpRoom D Q p := W.oldPrice j has s S x X
    change C30RTod5WrittenLorentzTensor (c30rTod5RawFromOneActualOriginalHome D Q C i b p s (C.chart i x))
    exact c30rTod5_the_actual_raw_switch_has_its_own_written_Lorentz_frame D Q C i p b x I O s NN
  rawOriginalClock j has x X :=
    c30rTod5_the_old_matched_temporality_reaches_every_actual_raw_shell_room
      D Q W.origTime W.origSmooth W.origRead W.origFuture (A.closedWrittenDoubleCover.repackNative L)
      (W.home j) (W.old j).2 (W.old j).1 x (W.atHome j X) (W.oldInside j has X)
      (W.oldPrice j has 1 W.one x X).1
  rawAnnularClock j l sw s S x X := by
    let C := A.closedWrittenDoubleCover.repackNative L
    let z := actualAxisRepack.symm (0,C.chart (.inl (W.old j)) x)
    have G : (W.kind j).hasRaw := by rw [sw]; trivial
    have old := W.oldPrice j G s S x X
    rcases W.shellPrice j l sw s S x X with h|⟨floor,P⟩
    · subst s
      exact c30rTod5_the_old_matched_temporality_reaches_every_actual_raw_shell_room
        D Q W.origTime W.origSmooth W.origRead W.origFuture C
        (W.home j) (W.old j).2 (W.old j).1 x (W.atHome j X) (W.oldInside j G X) old.1
    · have sgn := (c30rTod5_the_real_AF_and_inner_annuli_pay_the_sharp_clock_sign_from_their_own_original_scalar_prices
        D Q (W.old j).2 z old.1 s (W.band S) floor P).2
      rw [c30rTod5_raw_switch_keeps_the_same_measured_inverse_clock_entry
        D Q C (W.home j) (W.old j).2 (W.old j).1 x (W.atHome j X) (W.oldInside j G X) s old]
      exact sgn
  modelTemporal := W.modelTemporal
  cutSmooth j l sw := by
    let C := A.closedWrittenDoubleCover.repackNative L
    have h : (W.kind j).modelLabel=some l := by rw [sw]; rfl
    have e : W.home j=.inr (W.terminal j) := W.actualTerminal j l h
    have G : W.room j⊆(C.chart (.inr (W.terminal j))).source := by
      rw [←e]; exact W.atHome j
    rw [e]
    exact c30rTod5_the_actual_finite_radial_cutoff_is_smooth_on_its_real_reflected_shell_rooms
      A L W.side W.lo W.hi W.sideDisjoint (W.terminal j) l (W.loPositive l) (W.properBand l)
      (W.room j) G (W.sameSideRoom j l h)
  cutBounds j l sw x X := by
    change W.trueCutoff (((A.closedWrittenDoubleCover.repackNative L).chart (W.home j)).symm
      ((A.closedWrittenDoubleCover.repackNative L).chart (W.home j) x))∈Icc (0:ℝ) 1
    rw [((A.closedWrittenDoubleCover.repackNative L).chart (W.home j)).left_inv (W.atHome j X)]
    have h : (W.kind j).modelLabel=some l := by rw [sw]; rfl
    rw [W.trueCutoff_reads_same_label x l (W.sameSideRoom j l h x X)]
    exact (c30rTod5_actual_radial_fill_cutoff_lives_in_the_same_physical_units _ _ (W.properBand l)).2.1 _
  cutOriginal j h x X := by
    simp only [Function.comp_apply,((A.closedWrittenDoubleCover.repackNative L).chart (W.home j)).left_inv
      (W.atHome j X)]
    exact (c30rTod5_actual_end_cutoff_has_one_value_on_both_copies_and_is_zero_off_its_actual_support
      W.side W.lo W.hi x).2 (W.originalFar j h x X) W.properBand
  cutCap j l h x X := by
    simp only [Function.comp_apply,((A.closedWrittenDoubleCover.repackNative L).chart (W.home j)).left_inv
      (W.atHome j X)]
    have E : (W.kind j).modelLabel=some l := by rw [h]; rfl
    rw [W.trueCutoff_reads_same_label x l (W.sameSideRoom j l E x X)]
    exact (c30rTod5_actual_radial_fill_cutoff_lives_in_the_same_physical_units _ _ (W.properBand l)).2.2.1 _
      (W.capPlateau j l h x X)
  cutSame j k x X Y := by
    simp only [Function.comp_apply,((A.closedWrittenDoubleCover.repackNative L).chart (W.home j)).left_inv
      (W.atHome j X),((A.closedWrittenDoubleCover.repackNative L).chart (W.home k)).left_inv (W.atHome k Y)]
  sameEnd j k l l' x X Y a b := by
    by_contra M
    exact Set.disjoint_left.mp (W.sideDisjoint M) (W.sameSideRoom j l a x X) (W.sameSideRoom k l' b x Y)
  rawSame j k R R' s S x X Y :=
    c30rTod5_the_actual_original_tensor_in_its_shell_chart_glues_independently_of_the_old_anchor
      D Q A L W.native (W.home j) (W.home k) (W.old j).2 (W.old k).2 (W.old j).1 (W.old k).1
      x s (W.atHome j X) (W.atHome k Y) (W.oldInside j R X) (W.oldInside k R' Y)
  modelSame j k l a b s S x X Y := by
    let C := A.closedWrittenDoubleCover.repackNative L
    let i := W.home j
    let k' := W.home k
    obtain ⟨φ,φr,t,r,γ,γ',Z,Z',eq,sh,g,g'⟩ := W.angular j k l a b s S x ⟨X,Y⟩
    have N : W.home j=.inr (W.terminal j) := W.actualTerminal j l a
    have P : W.home k=.inr (W.terminal k) := W.actualTerminal k l b
    have O : x∈(C.chart (.inr (W.terminal j))).source := by
      rw [←N]; exact W.atHome j X
    have O' : x∈(C.chart (.inr (W.terminal k))).source := by
      rw [←P]; exact W.atHome k Y
    have h := c30rTod5_one_model_of_one_actual_terminal_label_obeys_its_native_signed_cocycle
      A L (W.terminal j) (W.terminal k) φ φr x O O'
    change W.model j s (C.chart i x)=
      (actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition i k') (C.chart i x))).transpose*
        W.model k s (C.chart k' x)*actualFillingStationaryBlock
          (actualSpatialJacobian (C.trueTransition i k') (C.chart i x))
    rw [show i=.inr (W.terminal j) from N,show k'=.inr (W.terminal k) from P]
    exact h t r γ γ' Z Z' (W.model j s (C.chart (.inr (W.terminal j)) x))
      (W.model k s (C.chart (.inr (W.terminal k)) x))
      (by simpa only [N] using eq) (by simpa only [N] using sh)
      (by simpa only [N] using g) (by simpa only [P] using g')

end C30RTod5ActualOneFillFromItsTrueRawAndAngularData
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5ActualOneFillFromItsTrueRawAndAngularData.oldPrice
#print axioms EMClassification.Tod4.C30RTod5ActualOneFillFromItsTrueRawAndAngularData.physicalFilling
