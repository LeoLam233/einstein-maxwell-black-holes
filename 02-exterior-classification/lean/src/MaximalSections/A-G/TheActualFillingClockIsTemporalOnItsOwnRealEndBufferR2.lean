import C30RTod5TheOriginalSwitchBufferSeparatesTheActualOldAndJoinedFutureColumnsR2
import C30RTod5TheSamePhysicalSharpRankIsNaturalUnderEveryActualFixedClockSpatialChangeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

namespace C30RTod5PhysicalRawAndModelSource

variable {B I J N : Type*} [TopologicalSpace B] {d : B→ℝ}
variable {C : ActualPhysicalDoubleChartCover d I SpaceModel} {P : Set ℝ}

theorem actual_home_is_temporal_in_its_real_switch_or_cap
    (W : C30RTod5PhysicalRawAndModelSource C P J N)
    (j : J) (l : N) (h : (W.kind j).modelLabel=some l) (s : ℝ) (S : s∈P)
    (x : ActualFillingDouble d) (X : x∈W.room j) :
    C30RTod5WrittenTemporalTensor (W.tensor j s (C.chart (W.home j) x)) := by
  let y := C.chart (W.home j) x
  cases G : W.kind j with
  | original => simp [G,ActualC30RNativeFillKind.modelLabel] at h
  | cap k =>
    simpa only [C30RTod5PhysicalRawAndModelSource.tensor,G] using W.modelTemporal j l h s S x X
  | switch k =>
    have r : (W.kind j).hasRaw := by rw [G]; trivial
    obtain ⟨dG,sG,F,fG⟩ := W.rawFrame j r s S x X
    obtain ⟨⟨dM,sM,E,fM⟩,tM⟩ := W.modelTemporal j l h s S x X
    have q := c30rTod5_native_physical_annular_switch_has_the_exact_two_endpoints_its_own_lorentz_frame_and_temporal_covector
      (W.G j s y) (W.M j s y) (W.cut j y) (W.cutBounds j k G x X)
      (isUnit_iff_ne_zero.mpr dG.ne) (isUnit_iff_ne_zero.mpr dM.ne) sG sM
      (W.rawAnnularClock j k G s S x X) tM F E fG fM
    dsimp only at q
    unfold tensor
    rw [G]
    exact ⟨⟨q.2.2.1,q.2.2.2.1,q.2.2.2.2.2⟩,q.2.2.2.2.1⟩

/-- The physical time covector does not acquire a new price when
the same end event is read in any other actual stationary chart.
Its strict time sign really comes from the exact cutoff and model,
and is not a separate hypothesis on the completed tensor. -/
theorem actual_inverse_time_is_temporal_in_every_true_chart_of_a_modelled_room
    (W : C30RTod5PhysicalRawAndModelSource C P J N)
    (j : J) (l : N) (h : (W.kind j).modelLabel=some l) (s : ℝ) (S : s∈P)
    (x : ActualFillingDouble d) (X : x∈W.room j)
    (i : I) (Y : x∈(C.chart i).source) :
    let F := W.signedPhysicalSeed.wholeGenuineFamily
    ((F.actualTensor s i (C.chart i x))⁻¹) 0 0<0 := by
  intro F
  let k := W.home j
  let y := C.chart i x
  let z := C.chart k x
  let J := actualSpatialJacobian (C.trueTransition i k) y
  let B := actualFillingStationaryBlock J
  have K : x∈(C.chart k).source := W.atHome j X
  have E : F.actualTensor s i y=B.transpose*F.actualTensor s k z*B :=
    F.glued_covariance S i k x ⟨Y,K⟩
  have dn (j : I) (X : x∈(C.chart j).source) :
      (F.actualTensor s j (C.chart j x)).det≠0 :=
    (F.physical_sign_and_frame S (i:=j) ((C.chart j).map_source X)).1.ne
  have m := W.actual_physical_filling_reads_its_written_home s S j x X
  have realT : ((F.actualTensor s k z)⁻¹) 0 0<0 := m.symm ▸
    (W.actual_home_is_temporal_in_its_real_switch_or_cap j l h s S x X).2
  exact ((actualFilling_original_stationary_inverse_time_column_gives_its_same_spatial_shift_on_overlaps
    J _ _ (dn i Y) (dn k K) E).1).trans_lt realT

end C30RTod5PhysicalRawAndModelSource

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {K : Set (C30RBase H)} {d : K→ℝ} {T E N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype N]
variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q : ActualNormalizedErnstPotentials H}
  {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {S₀ : Set ℝ}
  {R : C30RTod5ActualSameTruncationShellRoster A L N}

theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualClockInTheWholeRealTemporalBuffer
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (a : Bool×C30RBase H) (b : T) (s : ℝ) (S : s∈S₀)
    (i : C30RTod5SignedFillIndex H T) (x : ActualFillingDouble d)
    (X : x∈((A.closedWrittenDoubleCover.repackNative L).chart i).source)
    (V : x∈R.actualTemporalEndZone) :
    let y := (A.closedWrittenDoubleCover.repackNative L).chart i x
    (((W.actualWholePhysicalFill a b).actualTensor s i y)⁻¹) 0 0<0 := by
  obtain ⟨j,l,J,t⟩ := R.physicalRoom_on_the_full_actual_temporal_end_zone x V
  exact (W.physicalRoomBook a b).physicalFilling.actual_inverse_time_is_temporal_in_every_true_chart_of_a_modelled_room
    j l t s S x J i X

/-- The unchanged sector of the constructed physical filling reads
the original rank family in every one of its actual charts. Even if
the chosen chart is terminal, the true stationary change transports
the same old Killing norm and same raw coefficients, not a new
rank weight. This is precisely the region where the original
carried time-one normal may be used. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualTrueRankOnTheUnchangedPhysicalRoom
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (a : Bool×C30RBase H) (b : T) (s : ℝ) (S : s∈S₀)
    (i : C30RTod5SignedFillIndex H T) (x : ActualFillingDouble d)
    (X : x∈((A.closedWrittenDoubleCover.repackNative L).chart i).source)
    (U : x.val.2∉R.baseClosed)
    (f : c30rOriginalF H (D.product (0,x.val.2.val)).val<1) :
    let C := A.closedWrittenDoubleCover.repackNative L
    let y := C.chart i x
    let G := (W.actualWholePhysicalFill a b).actualTensor
    sharpNorm (G 1 i y) stationTime<1 ∧
      ∃ (a l : ℝ),0<a∧l∈Icc (0:ℝ) 1∧G s i y=horizontalSharpMetric (G 1 i y) stationTime l a := by
  intro C y G
  have dp := C30RTod5PhysicalEndModelsForTheSameRadialRoster.genuineOldDistancePositive R x.val.2 U
  have P : ∃ (q : Bool×C30RBase H),x∈(C.chart (.inl q)).source := by
    obtain ⟨q,Q'⟩ := A.cover_pos x.val.2 dp
    have h := actualFillingDouble_abs_coordinate d A.dnonneg x
    have N : x.val.1≠0 := by
      intro e; rw [e,abs_zero] at h; exact dp.ne' h.symm
    by_cases X : 0<x.val.1
    · refine ⟨(true,q),?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (true,q))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (true,q))]
      exact ⟨Q',X⟩
    · refine ⟨(false,q),?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (false,q))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (false,q))]
      exact ⟨Q',lt_of_le_of_ne (le_of_not_gt X) N⟩
  obtain ⟨q,Y⟩ := P
  let j : C30RTod5ActualFillRoomIndex (C30RBase H) T := .original q
  let o : C30RTod5SignedFillIndex H T := .inl q
  let z := C.chart o x
  let w := actualAxisRepack.symm (0,z)
  let B := (W.physicalRoomBook a b).physicalFilling
  have Xo : x∈B.room j := ⟨Y,U⟩
  have Yw : c30rInsideSource H q.2 w := ((W.physicalRoomBook a b).oldPrice j (by trivial) 1 W.one x Xo).1
  have h0 := W.oldChartReads q x Y
  have f' : c30rOriginalF H (c30rSourceRoom D q.2 w)<1 := h0.1.symm ▸ f
  have Ax : 0<c30rSharpFactor Q s (c30rSourceRoom D q.2 w) :=
    (c30rGlobalSharpPrices Q s (W.band S) _ f').1
  let factor := c30rSharpFactor Q s (c30rSourceRoom D q.2 w)
  let ell := c30rSourceLambda s
  let g := c30rSourceMetric D q.2 w
  have old1 : c30rGSharpFromOriginal D Q q.2 1 w=g := by
    ext i' j'
    rw [c30rEveryChartReadsSameSharpGlobalTensor D Q q.2 1 w Yw i' j',c30rSharpIdentityAtOriginalParameter]
    rfl
  have read (s : ℝ) (S : s∈S₀) : G s o z=c30rGSharpFromOriginal D Q q.2 s w := by
    have rt := B.actual_physical_filling_reads_its_written_home s S j x Xo
    change G s o z=B.tensor j s z at rt
    have T := (C.true_transition_reads_the_same_point o o x Y Y).2
    let J := actualFillingStationaryBlock (actualSpatialJacobian (C.trueTransition o o) z)
    have I := C.true_stationary_overlap_blocks o o o x Y Y Y
    have J1 : J=1 := I.1.trans I.2.1
    change G s o z=J.transpose*c30rGSharpFromOriginal D Q q.2 s
      (actualAxisRepack.symm (0,C.trueTransition o o z))*J at rt
    rwa [J1,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one,T] at rt
  let J := actualSpatialJacobian (C.trueTransition i o) y
  let P := actualFillingStationaryBlock J
  have h_old : G 1 i y=P.transpose*g*P := by
    have h := (W.actualWholePhysicalFill a b).glued_covariance W.one i o x ⟨X,Y⟩
    change G 1 i y=P.transpose*G 1 o z*P at h
    rwa [read 1 W.one,old1] at h
  have h_sharp : G s i y=P.transpose*horizontalSharpMetric g stationTime ell factor*P := by
    have h := (W.actualWholePhysicalFill a b).glued_covariance S i o x ⟨X,Y⟩
    change G s i y=P.transpose*G s o z*P at h
    rw [read s S] at h
    exact h
  obtain ⟨f0,r⟩ := c30rTod5_the_original_sharp_rank_and_old_Killing_square_are_their_true_stationary_chart_congruences
    g J ell factor
  refine ⟨?_,factor,ell,Ax,c30rLambda_price s (W.band S),?_⟩
  · rw [h_old,f0,c30rSourceMetricClock D q.2 w Yw]
    exact f'
  · rw [h_old,r]
    exact h_sharp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualClockInTheWholeRealTemporalBuffer
#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualTrueRankOnTheUnchangedPhysicalRoom
