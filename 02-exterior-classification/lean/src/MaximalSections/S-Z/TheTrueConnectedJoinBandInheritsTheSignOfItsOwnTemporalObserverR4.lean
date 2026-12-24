import C30RTod5OriginalNormalOrientationR2
import C30RTod5TheTrueComparisonObserverKeepsEveryControlledOriginalRimAngleR3
import C30RTod5OneRegisteredSharpHeightWritesItsActualFixedPhysicalComparisonTubeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology BoundedContinuousFunction ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B]

/-- The true weighted angle cannot switch signs in a connected
finite band whose fixed comparison clock is temporal. One
actually measured sign at the matching rim suffices, including
when the stationary coordinate vector is spacelike in the band.
The signed comparison uses only each graph's own two conormals. -/
theorem c30rTod5_one_actual_matching_rim_sign_orients_the_entire_true_temporal_comparison_band
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (u u₀ : B→ℝ)
    (C : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (C₀ : ∀ p,ContDiffOn ℝ 2 (u₀∘(A.chart p).symm) (A.chart p).target)
    (P : D.pressureAdmissible s u)
    (Lor : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (K : Set B) (Kc : IsConnected K) :
    let R := D.registerSameHeight s u C P
    let Q := fun p=>R.writtenFixedComparisonPressure u₀ p (A.chart p p)
    let v := fun p=>R.writtenFixedComparisonAngle u₀ p (A.chart p p)
    (∀ x∈K,0<Q x) →
    (∃ x∈K,0<v x) →
      ∀ x∈K,1≤v x := by
  intro R Q v T anchor
  have sy (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      (D.metricAt s p (actualFillingNativeADMRead p y)).transpose=
        D.metricAt s p (actualFillingNativeADMRead p y) := by
    rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
    unfold actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p y Y,Matrix.mul_assoc]
  obtain ⟨_,vC,read⟩ :=
    c30rTod5_the_same_registered_sharp_angle_and_clock_read_at_every_true_stationary_height
      A D s u u₀ C C₀ P sy
  have measures (p : B) (X : p∈K) :
      ∃ (G : Cov2) (z n W : SpaceTimeModel) (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel),
        (G z).transpose=G z ∧ (∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b)) ∧
        chartB G z n n= -1 ∧ chartB G z W W= -1 ∧ v p= -chartB G z n W := by
    let e := A.chart p
    let y := e p
    have Y : y∈e.target := e.map_source (A.memSource p)
    let z := actualFillingNativeADMRead p y
    let G := D.metricAt s p
    let w := u∘e.symm
    let σ := c30rTod5TrueComparisonClock (u₀∘e.symm) 0
    let n := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w) z
    let W := graphActualTemporalObserver G σ z
    have yF : e.symm y=p := e.left_inv (A.memSource p)
    have S := sy p y Y
    have Dn : IsUnit (G z).det :=
      isUnit_iff_ne_zero.mpr ((actualFilling_native_ADM_metric_same_negative_and_symmetric D s p y Y).1.ne)
    have S' : ((G z)⁻¹).transpose=(G z)⁻¹ := by rw [Matrix.transpose_nonsing_inv,S]
    have pressure : 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) z := by
      have same (i : Ix3) :
          actualGraphVerticalPhysicalSlope w z i=actualFillingNativeGraphSlope A u p z i :=
        actualGraph_same_regraph_actual_slope_in_Appendix_axis w (actualAxisRepack z).2 i
      unfold stationaryGraphPressure
      simp only [same]
      exact P p y Y
    obtain ⟨J,F⟩ := Lor p y Y
    have FF (a b : SpaceTimeModel) : chartB G z a b=graphMinkowskiPair (J a) (J b) :=
      (c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z a b S).symm.trans (F a b)
    have info := read p y Y 0 0
    change Q (e.symm y)=graphActualClockSquare G σ z ∧ v (e.symm y)= -chartB G z n W at info
    rw [yF] at info
    exact ⟨G,z,n,W,J,S,FF,
      actualGraph_written_same_physical_normal_is_unit G _ z S Dn S' pressure,
      actualGraph_temporalObserver_unit G σ z Dn (info.1 ▸ T p X),info.2⟩
  have zv (p : B) (X : p∈K) : v p≠0 := by
    obtain ⟨G,z,n,W,J,_,Jg,nU,WU,read⟩ := measures p X
    intro e
    have neg : chartB G z n W=0 := neg_eq_zero.mp (read.symm.trans e)
    have N : J n≠0 := by
      intro hn
      rw [Jg,hn] at nU
      simp [graphMinkowskiPair] at nU
    have net : 0≤graphMinkowskiPair (J W) (J W) :=
      c30rLead14_minkowski_causal_perp_written (J n) (J W) N
        (by rw [←Jg,nU]; norm_num) ((Jg n W).symm.trans neg)
    rw [←Jg,WU] at net
    norm_num at net
  let E : Set K := {x|0<v x.val}
  have cont : Continuous (fun x : K=>v x.val) :=
    continuousOn_iff_continuous_domRestrict.mp (fun x X=>(vC x (T x X)).continuousWithinAt)
  have Eo : IsOpen E := isOpen_Ioi.preimage cont
  have Ec : IsClosed E := by
    have eq : E=(fun x : K=>v x.val) ⁻¹' Ici (0:ℝ) := by
      ext x
      exact ⟨fun h=>(show 0<v x.val from h).le,fun h=>
        lt_of_le_of_ne (show 0≤v x.val from h) (Ne.symm (zv x.val x.property))⟩
    rw [eq]
    exact isClosed_Ici.preimage cont
  letI : PreconnectedSpace K := Subtype.preconnectedSpace Kc.2
  obtain ⟨x,X,sign⟩ := anchor
  have all : E=univ := (show IsClopen E from ⟨Ec,Eo⟩).eq_univ ⟨⟨x,X⟩,sign⟩
  intro p Xp
  have POS : (⟨p,Xp⟩:K)∈E := all.symm ▸ mem_univ _
  obtain ⟨G,z,n,W,J,S,Jg,nU,WU,read⟩ := measures p Xp
  have Dp : 0< -chartB G z n W := read ▸ POS
  rw [read]
  exact (c30rTod5_the_same_original_unit_graph_normal_transfers_its_native_rim_angle_to_the_fixed_future_observer
    G z n W W S J Jg nU WU WU Dp (by rw [WU]; norm_num)).1

#print axioms c30rTod5_one_actual_matching_rim_sign_orients_the_entire_true_temporal_comparison_band
end
end EMClassification.Tod4
