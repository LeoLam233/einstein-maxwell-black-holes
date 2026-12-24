import C30RTod5TheOriginalCarriedAndJoinedTemporalNormalsMakeOneSmoothPhysicalFutureColumnR3
import TOD4_HORIZONTAL_SHARP_INVERSE_R3
import TOD4_TOD5_GRAPH_ACTUAL_TRUE_CORE_ERNST_RANK_FACTORS_KEEP_COMMON_POSITIVE_BOUNDS_DOWN_TO_ZERO_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B]

private theorem c30rTod5_true_raw_rank_pair_in_the_original_written_vector
    (G : Cov2) (x u v : SpaceTimeModel) :
    chartB G x u v=frameTwoEval (G x) u.ofLp v.ofLp := by
  rw [chartB_eval,frameTwoEval_read]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem c30rTod5_true_old_timelike_vector_retains_negative_square_under_the_whole_raw_rank_range
    (g : Cov2) (z u : SpaceTimeModel) (a ell : ℝ) (a₀ : 0<a)
    (e₀ : 0≤ell) (e₁ : ell≤1) (f : sharpNorm (g z) stationTime<1)
    (old : chartB g z u u<0) :
    chartB (fun z=>horizontalSharpMetric (g z) stationTime ell a) z u u<0 := by
  let f₀ := sharpNorm (g z) stationTime
  let b := horizontalSharpBase (g z) stationTime ell
  have C := (sharp_parameters_positive ell f₀ e₀ e₁ f).2
  rw [c30rTod5_true_raw_rank_pair_in_the_original_written_vector] at old ⊢
  have r := horizontalSharp_base_directional_square (g z) stationTime u.ofLp ell
  have N : 0≤(sharpC ell f₀/(sharpQ ell f₀)^2)*(u.ofLp ⬝ᵥ ((g z) *ᵥ stationTime))^2 :=
    mul_nonneg (div_nonneg C (sq_nonneg _)) (sq_nonneg _)
  have p : frameTwoEval b u.ofLp u.ofLp<0 := by
    change frameTwoEval (horizontalSharpBase (g z) stationTime ell) u.ofLp u.ofLp<0
    linarith only [r,old,N]
  change frameTwoEval (a • b) u.ofLp u.ofLp<0
  unfold frameTwoEval
  rw [Matrix.smul_mulVec,dotProduct_smul]
  exact mul_neg_of_pos_of_neg a₀ p

/-- In an unchanged true physical room, the old time-one normal and
every old future timelike path vector retain their timelike squares
and their negative mixed pairing. Timelike cones are not randomly
reselected for each parameter. The sign is carried in the same raw
rank family from 1 by positive square and continuity on the entire
actual parameter interval. -/
theorem c30rTod5_the_same_old_clock_normal_keeps_its_actual_future_path_cone_in_the_true_rank_core
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (d : ℝ) (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) (s : ℝ)
    (S : s∈Icc d (1:ℝ))
    (joint : ∀ i j,ContinuousOn (fun r=>F.G r p y i j) (Icc d (1:ℝ)))
    (Lor : ∀ r∈Icc d (1:ℝ),∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (L a) (L b))
    (rank : ∀ r∈Icc d (1:ℝ),∃ (a ell : ℝ),0<a∧ell∈Icc (0:ℝ) 1∧
      F.G r p y=horizontalSharpMetric (F.G 1 p y) stationTime ell a)
    (oldNorm : sharpNorm (F.G 1 p y) stationTime<1)
    (oldTime : ((F.G 1 p y)⁻¹) 0 0<0)
    (r : ℝ) (u : SpaceModel) (R : 0<r)
    (oldPath : let G := (F.nativeSharp 1).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let v := actualAxisRepack.symm (r,u)
      chartB G z v v<0) :
    let G := (F.nativeSharp s).metricAt 0 p
    let z := actualFillingNativeADMRead p y
    let v := actualAxisRepack.symm (r,u)
    let W := actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y))
    chartB G z W W<0 ∧ chartB G z v v<0 ∧ chartB G z v W<0 := by
  intro G z v W
  let G' (t : ℝ) := (F.nativeSharp t).metricAt 0 p
  have reads (t : ℝ) : G' t z=F.G t p y := F.nativeSharpReadsAllOriginalMetricSlots t 0 p y
  have unit : IsUnit (G' 1 z).det := by rw [reads]; exact isUnit_iff_ne_zero.mpr (F.negative 1 p y Y).ne
  have time : ((G' 1 z)⁻¹) 0 0<0 := by rwa [reads]
  have normal : ∀ a,chartB (G' 1) z a W=a 0/((G' 1 z)⁻¹) 0 0 := by
    have E := c30rTod5_actual_unit_time_column_pairs_as_the_original_clock_not_as_the_Killing_vector (G' 1) z unit time.ne
    change ∀ a,chartB (G' 1) z a (actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G' 1 z)))=_
      at E
    simpa only [reads,W] using E
  have normW : chartB (G' 1) z W W<0 := by
    rw [normal,(c30rLead14_actualAxisRepack_symm_reads_all_slots
      ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (F.G 1 p y))).1]
    exact div_neg_of_pos_of_neg zero_lt_one time
  have start : chartB (G' 1) z v W<0 := by
    rw [normal,(c30rLead14_actualAxisRepack_symm_reads_all_slots (r,u)).1]
    exact div_neg_of_pos_of_neg R time
  have remains (t : ℝ) (T : t∈Icc d (1:ℝ)) (a : SpaceTimeModel)
      (H : chartB (G' 1) z a a<0) : chartB (G' t) z a a<0 := by
    obtain ⟨b,ell,bp,E,h⟩ := rank t T
    have Old : chartB (fun _=>F.G 1 p y) z a a<0 := by
      simpa only [chartB_eval,reads] using H
    have K := c30rTod5_true_old_timelike_vector_retains_negative_square_under_the_whole_raw_rank_range
      (fun _=>F.G 1 p y) z a b ell bp E.1 E.2 oldNorm Old
    simpa only [chartB_eval,reads,h] using K
  let q := fun t=>chartB (G' t) z v W
  have qc : ContinuousOn q (Icc d (1:ℝ)) := by
    simp only [q,chartB_eval,reads]
    exact continuousOn_finset_sum _ (fun i _=>
      continuousOn_finset_sum _ (fun j _=>(joint i j).mul continuousOn_const))
  have nz (t : ℝ) (T : t∈Icc d (1:ℝ)) : q t≠0 := by
    obtain ⟨L,Lr⟩ := Lor t T
    have sym : (G' t z).transpose=G' t z := by rw [reads]; exact F.symmetric t p y Y
    have read (a b : SpaceTimeModel) : chartB (G' t) z a b=graphMinkowskiPair (L a) (L b) := by
      rw [←c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator (G' t) z a b sym,reads,Lr]
    have u₀ := remains t T v oldPath
    have w₀ := remains t T W normW
    rw [read] at u₀ w₀
    change chartB (G' t) z v W≠0
    rw [read]
    exact c30rTod5_written_timelike_pair_does_not_vanish _ _ u₀ w₀
  have neg : q s<0 := by
    have one : (1:ℝ)∈Icc d 1 := ⟨S.1.trans S.2,le_rfl⟩
    by_contra! h
    obtain ⟨a,A₀,Z⟩ := (convex_Icc d (1:ℝ)).isPreconnected.image q qc |>.Icc_subset
      (mem_image_of_mem q one) (mem_image_of_mem q S) ⟨start.le,h⟩
    exact nz a A₀ Z
  exact ⟨remains s S W normW,remains s S v oldPath,neg⟩

#print axioms c30rTod5_the_same_old_clock_normal_keeps_its_actual_future_path_cone_in_the_true_rank_core
end
end EMClassification.Tod4
