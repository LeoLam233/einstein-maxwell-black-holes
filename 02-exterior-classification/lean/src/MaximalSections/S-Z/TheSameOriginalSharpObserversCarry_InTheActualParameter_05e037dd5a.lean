import C30RTod5TheActualFillingClockIsTemporalOnItsOwnRealEndBufferR2
import C30RTod5TheTrueRawRankFamilyCarriesBothTheOldTimeOneNormalAndTheOldPathConeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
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
  {L : (ℝ×E)≃L[ℝ]SpaceModel}
  {R : C30RTod5ActualSameTruncationShellRoster A L N}

/-- Once the old original section has paid f<1, the single actual
compact sharp family produces its own continuous future direction
through the entire filled slice and the whole positive parameter
band. In the original core this is the old physical time-one
normal, carried by the sharper causal cone. On each true joined
end it is the normalized new temporal gradient. The interpolation
takes place strictly before the raw metric is modified. -/
theorem C30RTod5PhysicalEndModelsForTheSameRadialRoster.oneActualFutureColumnWithContinuousParameterOnTheSameSelectedSharpGraphAtlas
    (δ : ℝ)
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R (Icc δ 1))
    (old : Bool×C30RBase H) (terminal : T)
    (f : ∀ q : K,c30rOriginalF H (D.product (0,q.val)).val<1)
    (closedBuffer : ∀ l,IsClosed {q : K | q∈R.side l ∧ d q≤R.observerBufferRadius l})
    (j : ActualFillingDouble d→C30RTod5SignedFillIndex H T)
    (hj : ∀ p,p∈((A.closedWrittenDoubleCover.repackNative L).chart (j p)).source) :
    let C := A.closedWrittenDoubleCover.repackNative L
    let W' := W.actualWholePhysicalFill old terminal
    let B := ((W'.originalReferenceBookWithin W.one).asPrescribedStationaryCoordinateBook j hj).ownSpatialAtlas
    ∃ F : C30RTod5ActualSameFillingSharpFamily B,
      (∀ p,B.chart p=C.chart (j p)) ∧
      (∀ v∈Icc δ 1,∀ p y,F.G v p y=W'.actualTensor v (j p) y) ∧
      (∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
        (Icc δ 1×ˢ(B.chart p).target)) ∧
      (∀ s∈Icc δ 1,∀ p y,y∈(B.chart p).target→∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (F.G s p y) a b=graphMinkowskiPair (I a) (I b)) ∧
      (∀ p y,y∈(B.chart p).target→ContinuousOn (fun s=>
        (1-R.observerJoinCoefficient ((B.chart p).symm y)) •
          c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)+
        R.observerJoinCoefficient ((B.chart p).symm y) •
          c30rTod5ActualUnitTimeSpatialColumn (F.G s p y)) (Icc δ 1)) ∧
      (∀ s∈Icc δ 1,∃ U : C30RTod5PhysicalFutureAffineColumn B F s,∀ p y,
        U.v p y=(1-R.observerJoinCoefficient ((B.chart p).symm y)) •
          c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)+
          R.observerJoinCoefficient ((B.chart p).symm y) •
            c30rTod5ActualUnitTimeSpatialColumn (F.G s p y)) := by
  intro C W' B
  letI : T2Space (C30RBase H) := H.actualOutsideOrbitT2
  letI : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
  letI : IsManifold CutModel ∞ (ActualFillingDouble d) := C.sameDoubleIsManifold d
  obtain ⟨F,cj,joint,read,Lor,_⟩ := W'.genuineSharpOnTheSamePrescribedNativeCharts W.one j hj
  have code (s : ℝ) (S : s∈Icc δ 1) (p : ActualFillingDouble d) (y : SpaceModel) :
      F.G s p y=W'.actualTensor s (j p) y :=
    (F.nativeSharpReadsAllOriginalMetricSlots s 0 p y).symm.trans (read s S p y 0)
  have orth : ∀ p y,y∈(B.chart p).target→((F.G 1 p y)⁻¹) 0 0<0 := by
    intro p y Y
    rw [code 1 W.one p y]
    exact (W'.originalReferenceBookWithin W.one).temporal (j p) y ((cj p) ▸ Y)
  let V := R.actualTemporalEndZone
  have Vo : IsOpen V := by
    let π (x : ActualFillingDouble d) := x.val.2
    have πc : Continuous π := continuous_snd.comp continuous_subtype_val
    have dC : Continuous (fun p=>d (π p)) := A.dcont.comp πc
    exact isOpen_iUnion (fun l=>((R.sideOpen l).preimage πc).inter (isOpen_lt dC continuous_const))
  let χ := R.observerJoinCoefficient
  have χc : Continuous χ := R.observerJoinCoefficient_is_continuous_on_the_same_actual_double closedBuffer
  have stretch (s : ℝ) (S : s∈Icc δ 1) (p : ActualFillingDouble d) (y : SpaceModel)
      (Y : y∈(B.chart p).target) (VY : (B.chart p).symm y∈V) : ((F.G s p y)⁻¹) 0 0<0 := by
    let x := (B.chart p).symm y
    have X : x∈(C.chart (j p)).source := (cj p) ▸ (B.chart p).map_target Y
    have y₀ : C.chart (j p) x=y := by rw [←cj p]; exact (B.chart p).right_inv Y
    have G := W.actualClockInTheWholeRealTemporalBuffer old terminal s S (j p) x X VY
    change ((W'.actualTensor s (j p) (C.chart (j p) x))⁻¹) 0 0<0 at G
    rw [y₀,←code s S p y] at G
    exact G
  have core (s : ℝ) (S : s∈Icc δ 1) (p : ActualFillingDouble d) (y : SpaceModel)
      (Y : y∈(B.chart p).target) (Y' : χ ((B.chart p).symm y)<1) :
      let G := (F.nativeSharp s).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let U := actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y))
      chartB G z U U<0 := by
    intro G z U
    let x := (B.chart p).symm y
    have X : x∈(C.chart (j p)).source := (cj p) ▸ (B.chart p).map_target Y
    have y₀ : C.chart (j p) x=y := by rw [←cj p]; exact (B.chart p).right_inv Y
    have oldCore := (R.observerJoinCoefficient_carries_the_true_two_open_regions x).2.1 Y'
    have rank (t : ℝ) (T : t∈Icc δ 1) :
        sharpNorm (F.G 1 p y) stationTime<1 ∧
        ∃ (a l : ℝ),0<a∧l∈Icc (0:ℝ) 1∧F.G t p y=horizontalSharpMetric (F.G 1 p y) stationTime l a := by
      have h := W.actualTrueRankOnTheUnchangedPhysicalRoom old terminal t T (j p) x X oldCore (f x.val.2)
      change sharpNorm (W'.actualTensor 1 (j p) (C.chart (j p) x)) stationTime<1 ∧
        ∃ (a l : ℝ),0<a∧l∈Icc (0:ℝ) 1∧W'.actualTensor t (j p) (C.chart (j p) x)=
          horizontalSharpMetric (W'.actualTensor 1 (j p) (C.chart (j p) x)) stationTime l a at h
      rw [y₀,←code t T p y,←code 1 W.one p y] at h
      exact h
    have tj (a b : Ix4) : ContinuousOn (fun t=>F.G t p y a b) (Icc δ 1) :=
      ((joint p a b).comp ((contDiff_id.prodMk contDiff_const).contDiffOn) (fun t T=>⟨T,Y⟩)).continuousOn
    let G₀ := (F.nativeSharp 1).metricAt 0 p
    have r₀ : G₀ z=F.G 1 p y := F.nativeSharpReadsAllOriginalMetricSlots 1 0 p y
    have gN : IsUnit (G₀ z).det := by rw [r₀]; exact isUnit_iff_ne_zero.mpr (F.negative 1 p y Y).ne
    have gT : ((G₀ z)⁻¹) 0 0<0 := by rw [r₀]; exact orth p y Y
    have gU : chartB G₀ z U U<0 := by
      have h := c30rTod5_actual_unit_time_column_pairs_as_the_original_clock_not_as_the_Killing_vector
        G₀ z gN gT.ne U
      rw [r₀] at h
      change chartB G₀ z U U=U 0 / ((F.G 1 p y)⁻¹) 0 0 at h
      rw [h]
      change (1:ℝ) / ((F.G 1 p y)⁻¹) 0 0<0
      exact div_neg_of_pos_of_neg one_pos (orth p y Y)
    exact (c30rTod5_the_same_old_clock_normal_keeps_its_actual_future_path_cone_in_the_true_rank_core
      B F δ p y Y s S tj (fun t T=>Lor t T p y Y) (fun t T=>(rank t T).2)
      (rank s S).1 (orth p y Y) 1 (c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)) one_pos gU).1
  have varying (p : ActualFillingDouble d) (y : SpaceModel) (Y : y∈(B.chart p).target) :
      ContinuousOn (fun s => (1-χ ((B.chart p).symm y)) •
          c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)+
        χ ((B.chart p).symm y) • c30rTod5ActualUnitTimeSpatialColumn (F.G s p y)) (Icc δ 1) := by
    let x := (B.chart p).symm y
    have cut := R.observerJoinCoefficient_carries_the_true_two_open_regions x
    by_cases z : χ x=0
    · change ContinuousOn (fun s => (1-χ x) • c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)+
          χ x • c30rTod5ActualUnitTimeSpatialColumn (F.G s p y)) (Icc δ 1)
      simp only [z,sub_zero,one_smul,zero_smul,add_zero]
      exact continuousOn_const
    have xp : 0<χ x := lt_of_le_of_ne cut.1.1 (Ne.symm z)
    have XV : x∈V := cut.2.2 xp
    let Q : ℝ→Matrix Ix4 Ix4 ℝ := fun s=>F.G s p y
    have C (i k : Ix4) : ContDiffOn ℝ ∞ (fun s=>Q s i k) (Icc δ 1) :=
      (joint p i k).comp ((contDiff_id.prodMk contDiff_const).contDiffOn) (fun s S=>⟨S,Y⟩)
    have inv (i k : Ix4) : ContinuousOn (fun s=>(Q s)⁻¹ i k) (Icc δ 1) :=
      (actualMatrix_inverse_coefficient_contDiffOn (Icc δ 1) Q C
        (fun s _=>(F.negative s p y Y).ne) i k).continuousOn
    let zeta (i : Ix3) (s : ℝ) := (Q s)⁻¹ i.succ 0/(Q s)⁻¹ 0 0
    have V0 (i : Ix3) : ContinuousOn (zeta i) (Icc δ 1) :=
      (inv i.succ 0).div (inv 0 0) (fun s S=>(stretch s S p y Y XV).ne)
    have V1 (i : Ix3) :
        ContinuousOn (fun s=>zeta i s • endUnitAxis i) (Icc δ 1) :=
      (V0 i).smul (continuousOn_const : ContinuousOn (fun _ : ℝ=>endUnitAxis i) (Icc δ 1))
    have tc : ContinuousOn (fun s=>c30rTod5ActualUnitTimeSpatialColumn (F.G s p y)) (Icc δ 1) := by
      refine (continuousOn_finset_sum Finset.univ (fun i _=>V1 i)).congr ?_
      intro s _
      exact (sum_smul_endUnitAxis (c30rTod5ActualUnitTimeSpatialColumn (F.G s p y))).symm
    change ContinuousOn (fun s => (1-χ x) • c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y)+
      χ x • c30rTod5ActualUnitTimeSpatialColumn (F.G s p y)) (Icc δ 1)
    exact continuousOn_const.add ((continuousOn_const : ContinuousOn (fun _ : ℝ=>χ x) (Icc δ 1)).smul tc)
  refine ⟨F,cj,code,joint,Lor,varying,?_⟩
  intro s S
  exact c30rTod5_the_actual_old_normal_and_same_joined_temporal_normal_give_one_global_physical_time_column
    B F s V Vo χ χc (fun x=>(R.observerJoinCoefficient_carries_the_true_two_open_regions x).1)
    (R.observerJoinCoefficient_vanishes_as_a_germ_outside_the_actual_temporal_zone closedBuffer)
    orth (stretch s S) (core s S)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5PhysicalEndModelsForTheSameRadialRoster.oneActualFutureColumnWithContinuousParameterOnTheSameSelectedSharpGraphAtlas
