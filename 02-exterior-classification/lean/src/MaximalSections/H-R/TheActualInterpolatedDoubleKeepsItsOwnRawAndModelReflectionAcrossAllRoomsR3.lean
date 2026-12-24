import C30RTod5TheActualStationaryRawShellRespectsTheTrueCopyExchangeR2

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
variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q : ActualNormalizedErnstPotentials H}
  {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {S₀ : Set ℝ}
  {R : C30RTod5ActualSameTruncationShellRoster A L N}

private theorem c30rTod5_physical_temporal_blend_respects_the_actual_block_of_copy_exchange
    (J : Matrix Ix3 Ix3 ℝ) (χ : ℝ) (G M G' M' : Matrix Ix4 Ix4 ℝ)
    (GT : C30RTod5WrittenTemporalTensor G) (MT : C30RTod5WrittenTemporalTensor M)
    (GT' : C30RTod5WrittenTemporalTensor G') (MT' : C30RTod5WrittenTemporalTensor M')
    (g : G=(actualFillingStationaryBlock J).transpose*G'*actualFillingStationaryBlock J)
    (m : M=(actualFillingStationaryBlock J).transpose*M'*actualFillingStationaryBlock J) :
    c30rTod5GenuineNativeTemporalCutoff G M χ=
      (actualFillingStationaryBlock J).transpose*c30rTod5GenuineNativeTemporalCutoff G' M' χ*
        actualFillingStationaryBlock J := by
  obtain ⟨⟨gD,gS,F,gF⟩,gP⟩ := GT
  obtain ⟨⟨gD',gS',F',gF'⟩,gP'⟩ := GT'
  obtain ⟨⟨mD,mS,X,mX⟩,mP⟩ := MT
  obtain ⟨⟨mD',mS',X',mX'⟩,mP'⟩ := MT'
  exact c30rTod5_the_actual_native_annular_cutoff_respects_the_real_stationary_overlap_at_every_shift_parameter
    J G M G' M' χ 1 (isUnit_iff_ne_zero.mpr gD.ne) (isUnit_iff_ne_zero.mpr mD.ne)
    (isUnit_iff_ne_zero.mpr gD'.ne) (isUnit_iff_ne_zero.mpr mD'.ne) gS mS gS' mS'
    gP mP gP' mP' F X F' X' gF mX gF' mX' g m

/-- The matched raw sharp tensor and the literal rounded model of the
same end give the real reflection on the whole filled manifold. The
only model input beyond its original angular atlas is the read of
the same profile at the reflected signed radius, with no angular
flip and no changed time unit. This gives the copy exchange on the
full transition shell, where the coefficients are not flat. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualCompleteFillingReflection
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (oldDefault : Bool×C30RBase H) (terminalDefault : T)
    (s : ℝ) (S : s∈S₀)
    (modelRead :
      let C := A.closedWrittenDoubleCover.repackNative L
      ∀ j : T,∃ (a r : ℝ×E→ℝ) (γ : (ℝ×E)→E→L[ℝ]E→L[ℝ]ℝ) (Z : (ℝ×E)→E),
        ∀ (x : ActualFillingDouble d),x∈(C.chart (.inr j)).source→x.val.2∈R.side (R.label j)→
          ∀ u v,
          let y := L.symm (C.chart (.inr j) x)
          let w := (|y.1|,y.2)
          actualFillingPair4 (W.model j s (C.chart (.inr j) x)) u v=
            c30rTod5StationaryPhysicalCappedTube (a w) (r w) (γ w) (Z w)
              (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v)) :
    let C := A.closedWrittenDoubleCover.repackNative L
    let Rf := A.repackedNativeReflection L
    let η := actualFillingDoubleReflect d
    let F := W.actualWholePhysicalFill oldDefault terminalDefault
    ∀ (i : C30RTod5SignedFillIndex H T) (x : ActualFillingDouble d),x∈(C.chart i).source→
      F.actualTensor s i (C.chart i x)=
        (Rf.physicalBlock i).transpose*F.actualTensor s (Rf.other i) (C.chart (Rf.other i) (η x))*
          Rf.physicalBlock i := by
  intro C Rf η F i x I
  let B := W.physicalRoomBook oldDefault terminalDefault
  let G := B.physicalFilling
  let Idx := C30RTod5ActualFillRoomIndex (C30RBase H) T
  obtain ⟨j,X⟩ := R.physicalRegions_cover_the_actual_double x
  let k := C30RTod5ActualSameTruncationShellRoster.reflectedRoom j
  have Y : η x∈G.room k := R.reflectedRoom_covers_the_actual_opposite_copy j x X
  have X' : x∈G.room j := X
  let u := C.chart (G.home j) x
  let v := C.chart (G.home k) (η x)
  let P := Rf.physicalBlock (G.home j)
  have homes : G.home k=Rf.other (G.home j) := by
    cases j with
    | original b => cases b; rfl
    | switch t b => cases b; rfl
    | cap j => rfl
  have cutoff : G.cut j u=G.cut k v := by
    change B.trueCutoff ((C.chart (G.home j)).symm (C.chart (G.home j) x))=
      B.trueCutoff ((C.chart (G.home k)).symm (C.chart (G.home k) (η x)))
    rw [(C.chart (G.home j)).left_inv (G.atHome j X'),(C.chart (G.home k)).left_inv (G.atHome k Y)]
    rfl
  have modelParity (t : T) (Xt : x∈(C.chart (.inr t)).source) (Yt : x.val.2∈R.side (R.label t)) :
      W.model t s (C.chart (.inr t) x)=
        (Rf.physicalBlock (.inr t)).transpose*W.model t s (C.chart (.inr t) (η x))*Rf.physicalBlock (.inr t) := by
    obtain ⟨a,r,γ,Z,read⟩ := modelRead t
    let y := L.symm (C.chart (.inr t) x)
    let y' := L.symm (C.chart (.inr t) (η x))
    let w := (|y.1|,y.2)
    obtain ⟨Xt',read'⟩ := Rf.reader (.inr t) x Xt
    have move : y'=(-y.1,y.2) := by
      change L.symm (C.chart (.inr t) (η x))=(-y.1,y.2)
      have e : C.chart (.inr t) (η x)=L (-y.1,y.2) := read'
      rw [e,L.symm_apply_apply]
    have same : (|y'.1|,y'.2)=w := by rw [move]; exact Prod.ext (abs_neg _) rfl
    exact A.one_same_tube_tensor_in_a_true_signed_chart_has_the_actual_reflection_congruence L t
      (a w) (r w) (γ w) (Z w) _ _
      (read x Xt Yt)
      (fun u v=>by
        have Hread := read (η x) Xt' Yt u v
        change actualFillingPair4 (W.model t s (C.chart (.inr t) (η x))) u v =
          c30rTod5StationaryPhysicalCappedTube (a (|y'.1|,y'.2)) (r (|y'.1|,y'.2))
            (γ (|y'.1|,y'.2)) (Z (|y'.1|,y'.2))
            (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v) at Hread
        rw [same] at Hread
        exact Hread)
  have piece : G.tensor j s u=P.transpose*G.tensor k s v*P := by
    cases j with
    | original a =>
      rcases a with ⟨b,p⟩
      change c30rTod5RawFromOneActualOriginalHome D Q C (.inl (b,p)) b p s (C.chart (.inl (b,p)) x)=
        P.transpose*c30rTod5RawFromOneActualOriginalHome D Q C (.inl (!b,p)) (!b) p s (C.chart (.inl (!b,p)) (η x))*P
      exact c30rTod5_on_the_real_opposite_copy_the_raw_switch_has_exactly_the_true_reflecting_four_columns
        D Q A L p b (.inl (b,p)) x s X.1 X.1
    | cap t =>
      exact modelParity t X.1 X.2.1
    | switch t a =>
      rcases a with ⟨b,p⟩
      have raw : G.G (.switch t (b,p)) s u=P.transpose*G.G k s v*P :=
        c30rTod5_on_the_real_opposite_copy_the_raw_switch_has_exactly_the_true_reflecting_four_columns
          D Q A L p b (.inr t) x s X.1 X.2.1
      have model : G.M (.switch t (b,p)) s u=P.transpose*G.M k s v*P := modelParity t X.1 X.2.2.1
      have base : G.kind (.switch t (b,p))=.switch (R.label t) := rfl
      have mirror : G.kind k=.switch (R.label t) := rfl
      have rawF : C30RTod5WrittenTemporalTensor (G.G (.switch t (b,p)) s u) :=
        ⟨G.rawFrame _ (by rw [base]; trivial) s S x X',
          G.rawAnnularClock _ _ base s S x X'⟩
      have rawF' : C30RTod5WrittenTemporalTensor (G.G k s v) :=
        ⟨G.rawFrame _ (by rw [mirror]; trivial) s S (η x) Y,
          G.rawAnnularClock _ _ mirror s S (η x) Y⟩
      have modelF := G.modelTemporal (.switch t (b,p)) (R.label t) (by rw [base]; rfl) s S x X'
      have modelF' := G.modelTemporal k (R.label t) (by rw [mirror]; rfl) s S (η x) Y
      have Pm := c30rTod5_physical_temporal_blend_respects_the_actual_block_of_copy_exchange
        (actualSpatialTransferMatrix (Rf.frame (.inr t)).toContinuousLinearMap)
        (G.cut (.switch t (b,p)) u) _ _ _ _ rawF modelF rawF' modelF' raw model
      change c30rTod5GenuineNativeTemporalCutoff (G.G (.switch t (b,p)) s u) (G.M (.switch t (b,p)) s u)
        (G.cut (.switch t (b,p)) u)=P.transpose*
          c30rTod5GenuineNativeTemporalCutoff (G.G k s v) (G.M k s v) (G.cut (.switch t (b,p)) u)*P at Pm
      conv_rhs at Pm => rw [cutoff]
      simpa only [C30RTod5PhysicalRawAndModelSource.tensor,base,mirror] using Pm
  have first := G.actual_physical_filling_reads_its_written_home s S j x X'
  have next := G.actual_physical_filling_reads_its_written_home s S k (η x) Y
  have good := first.trans (piece.trans (congrArg (fun B=>P.transpose*B*P) next.symm))
  rw [homes] at good
  exact Rf.physical_reflection_congruence_on_every_chart F s S x
    ⟨G.home j,G.atHome j X',good⟩ i I

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.actualCompleteFillingReflection
