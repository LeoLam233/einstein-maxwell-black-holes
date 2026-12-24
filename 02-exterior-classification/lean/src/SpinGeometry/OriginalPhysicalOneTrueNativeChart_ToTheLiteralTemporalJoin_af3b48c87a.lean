import C30RSeatSpin.OriginalPhysicalTheTwoSameTrueTemporalClocksOnTheFixedCompactRimDirectlyBoundItsMeasuredNormalWithoutExtraJetReserve
import C30RTod5TheFixedActualComparisonHeightReadsTheSameTemporalPressureInEveryPhysicalChartR2
import C30RTod5TheMeasuredPhysicalAngleInEachBufferedRegionPaysTheSameNativeObserverRoomsR4

/-! At the overlap of the actual closed retained core and the
actual temporal join, the same native graph normal is measured by
two genuinely temporal clocks. On a true compact spatial chart
piece one upper angle controls the other, with no graph-dependent
constants or artificial observer. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [CompactSpace B] [IsManifold CutModel ∞ B]

theorem c30rTod2_the_same_centered_native_graph_transfers_its_late_reference_angle_to_its_literal_time_on_any_true_compact_overlap
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,
        actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (I a) (I b))
    (p : B) (J : Set ℝ) (Jc : IsCompact J) (JB : J⊆Icc δ (1:ℝ))
    (E : Set SpaceModel) (Ec : IsCompact E) (Et : E⊆(A.chart p).target)
    (w : B→ℝ) (wc : ∀ k,ContDiffOn ℝ 2 (w∘(A.chart k).symm) (A.chart k).target)
    (dt : ∀ r∈J,∀ y∈E,((F.G r p y)⁻¹) 0 0<0)
    (dw : ∀ r∈J,∀ y∈E,
      let x := (A.chart p).symm y
      0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (w∘(A.chart x).symm))
    (m : ℝ) (mp : 1≤m) :
    ∃ M≥1,∀ r∈J,∀ u : B→ℝ,
      ∀ (uc : ∀ k,ContDiffOn ℝ 2 (u∘(A.chart k).symm) (A.chart k).target)
        (P : (F.nativeSharp r).pressureAdmissible 0 u),
      ∀ y∈E,
      let x := (A.chart p).symm y
      let R := (F.nativeSharp r).registerSameHeight 0 u uc P
      R.writtenFixedComparisonAngle w x (A.chart x x)∈Icc 1 m →
      R.writtenFixedComparisonAngle (fun _=>0) x (A.chart x x)≤M := by
  let G : ℝ→Cov2 := fun r=>(F.nativeSharp r).metricAt 0 p
  let Q : SpaceTimeModel→L[ℝ]SpaceModel :=
    (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
  let O : Set SpaceTimeModel := Q ⁻¹' (A.chart p).target
  let W : Set (ℝ×SpaceTimeModel) := Icc δ (1:ℝ)×ˢO
  let emb : SpaceModel→SpaceTimeModel := fun y=>actualAxisRepack.symm (0,y)
  let K : Set (ℝ×SpaceTimeModel) := J×ˢ(emb '' E)
  let β := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) 0
  let θ := c30rTod5TrueComparisonClock (((fun _ : B=>0) : B→ℝ)∘(A.chart p).symm) 0
  have eQ (y : SpaceModel) : Q (emb y)=y := by
    change (actualAxisRepack (actualAxisRepack.symm ((0:ℝ),y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have Oo : IsOpen O := (A.chart p).open_target.preimage Q.continuous
  have Kc : IsCompact K := Jc.prod (Ec.image (actualAxisRepack.symm.continuous.comp
    (continuous_const.prodMk continuous_id)))
  have KW : K⊆W := by
    intro z Z
    refine ⟨JB Z.1,?_⟩
    obtain ⟨y,Y,h⟩ := Z.2
    change Q z.2∈(A.chart p).target
    rw [←h,eQ]
    exact Et Y
  have read (r : ℝ) (z : SpaceTimeModel) : G r z=F.G r p (Q z) := by
    have h : G r z=G r (actualFillingNativeADMRead p (Q z)) := by
      simp only [G,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,
        ContinuousLinearEquiv.apply_symm_apply]
      rfl
    exact h.trans (F.nativeSharpReadsAllOriginalMetricSlots r 0 p (Q z))
  have gc (i j : Ix4) :
      ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) W := by
    let f : ℝ×SpaceTimeModel→ℝ×SpaceModel := fun b=>(b.1,Q b.2)
    have fd : ContDiff ℝ ∞ f := contDiff_fst.prodMk (Q.contDiff.comp contDiff_snd)
    have eq : (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j)=
        (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 i j)∘f := by
      funext z
      exact congrArg (fun T : Matrix Ix4 Ix4 ℝ=>T i j) (read z.1 z.2)
    rw [eq]
    exact (joint p i j).comp fd.contDiffOn (fun b U=>⟨U.1,U.2⟩)
  have dn (z : ℝ×SpaceTimeModel) (Z : z∈W) : (G z.1 z.2).det≠0 := by
    rw [read]
    exact (F.negative z.1 p (Q z.2) Z.2).ne
  have sy (z : ℝ×SpaceTimeModel) (Z : z∈K) : (G z.1 z.2).transpose=G z.1 z.2 := by
    rw [read]
    exact F.symmetric z.1 p (Q z.2) (KW Z).2
  have frame (z : ℝ×SpaceTimeModel) (Z : z∈K) : ∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (I a) (I b) := by
    obtain ⟨I,H⟩ := Lor z.1 (KW Z).1 p (Q z.2) (KW Z).2
    exact ⟨I,fun a b=>by
      rw [←c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G z.1) z.2 a b (sy z Z),read]
      exact H a b⟩
  have bc : ContDiffOn ℝ 2 β O := by
    have Hw := (wc p).comp Q.contDiff.contDiffOn (fun _ X=>X)
    change ContDiffOn ℝ 2 (fun z=>(axisRead 0) z-((w∘(A.chart p).symm)∘Q) z+0) O
    exact ((axisRead 0).contDiff.contDiffOn.sub Hw).add contDiffOn_const
  have axisEq : θ=(axisRead 0 : SpaceTimeModel→ℝ) := by
    funext z
    change axisRead 0 z-0+0=_
    rw [sub_zero,add_zero]
  have tc : ContDiffOn ℝ 2 θ O := by rw [axisEq]; exact (axisRead 0).contDiff.contDiffOn
  have bp (z : ℝ×SpaceTimeModel) (Z : z∈K) : 0<graphActualClockSquare (G z.1) β z.2 := by
    obtain ⟨y,Y,h⟩ := Z.2
    rw [←h]
    change 0<graphActualClockSquare (G z.1) β (actualAxisRepack.symm (0,y))
    have h₀ := c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
      A (F.nativeSharp z.1) 0 w wc p y (Et Y) 0 0
    rw [h₀]
    exact dw z.1 Z.1 y Y
  have tp (z : ℝ×SpaceTimeModel) (Z : z∈K) : 0<graphActualClockSquare (G z.1) θ z.2 := by
    obtain ⟨y,Y,h⟩ := Z.2
    rw [←h,axisEq,c30rLead14_written_time_axis_square_is_the_true_inverse_slot,read,eQ]
    exact neg_pos.mpr (dt z.1 Z.1 y Y)
  obtain ⟨T,_,H⟩ :=
    c30rTod2_the_same_two_actual_temporal_clock_fields_on_a_compact_true_room_bound_the_moving_normal_angle_without_a_weighted_jet_reserve
      G β θ K Kc W KW O Oo (fun _ X=>X.2) gc dn bc tc sy frame bp tp m (zero_le_one.trans mp)
  refine ⟨max 1 T,le_max_left _ _,?_⟩
  intro r R u uc P y Y x Agraph old
  let z := emb y
  let a := actualFillingNativeGraphSlope A u p
  let n := stationaryGraphNormalCoord (G r) a z
  have Z : (r,z)∈K := ⟨R,⟨y,Y,rfl⟩⟩
  have flip : ((G r z)⁻¹).transpose=(G r z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,show (G r z).transpose=G r z from sy (r,z) Z]
  have du : IsUnit (G r z).det := isUnit_iff_ne_zero.mpr (dn (r,z) (KW Z))
  have pn : 0<stationaryGraphPressure (G r) a z := P p y (Et Y)
  have nu : chartB (G r) z n n= -1 :=
    actualGraph_written_same_physical_normal_is_unit (G r) a z (sy (r,z) Z) du flip pn
  have slope : actualGraphVerticalPhysicalSlope (u∘(A.chart p).symm)=a := by
    funext q i
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis (u∘(A.chart p).symm) (actualAxisRepack q).2 i
  have E₁ := c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
    A F r u w uc wc P p y (Et Y) 0 0
  rw [slope] at E₁
  have old₀ : -chartB (G r) z n (graphActualTemporalObserver (G r) β z)∈Ioc 0 m := by
    have E₂ : -chartB (G r) z n (graphActualTemporalObserver (G r) β z)∈Icc 1 m := E₁ ▸ old
    exact ⟨zero_lt_one.trans_le E₂.1,E₂.2⟩
  have E₂ := c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
    A F r u (fun _=>0) uc (fun _=>contDiffOn_const) P p y (Et Y) 0 0
  rw [slope] at E₂
  change Agraph.writtenFixedComparisonAngle (fun _=>0) x (A.chart x x)=
    -chartB (G r) z n (graphActualTemporalObserver (G r) θ z) at E₂
  rw [E₂]
  exact (neg_le_abs _).trans ((H (r,z) Z n nu old₀).trans (le_max_right _ _))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_centered_native_graph_transfers_its_late_reference_angle_to_its_literal_time_on_any_true_compact_overlap