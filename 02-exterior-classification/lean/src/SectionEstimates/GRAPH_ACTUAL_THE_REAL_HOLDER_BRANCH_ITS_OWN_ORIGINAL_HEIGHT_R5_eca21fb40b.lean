import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_COMPACT_STATIONARY_ADM_ZERO_WRITES_ITS_TRUE_FULL_JET_FLUX_WITH_ZERO_TIME_SOURCE_R6
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_CARRIER_SAME_FIRST_SECOND_READS_R2
import TOD4_GRAPH_ACTUAL_TILTED_NATIVE_GRADIENT_SYMBOL_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_INDUCED_POSITIVITY_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WINDOW_PRODUCTION_AND_DENSITY
import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_BOOTSTRAP_BASE_R2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak EMClassification.Tod3.ChartCovariance
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [Fintype ι]

set_option maxHeartbeats 32000000 in
/-- A normalized large-Holder zero of the actual compact-filled
stationary equation is smooth *as the same original height*.
The Holder Hessian is read from its own chart component, the
principal matrix is its genuine induced inverse, and the local
weak law is the actual fixed-density equation, not a modified one. -/
theorem actualFilling_the_same_original_compact_ADM_Holder_zero_is_smooth_by_its_own_physical_flux
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (T : ActualFillingHolderAtlas B ι) (q : ι→B) (Tq : ∀ i,T.chart i=A.chart (q i))
    (α : ℝ) (α₀ : 0<α) (α₁ : α<1) (x₀ : B)
    (v : ActualFillingNormalizedHolderDomain T α x₀) (s : ℝ)
    (P : D.pressureAdmissible s v.val.1)
    (U : ∀ p,ContDiffOn ℝ 2 ((v.val.1:B→ℝ)∘(A.chart p).symm) (A.chart p).target)
    (Z : (D.registerSameHeight s v.val.1 U P).residual=0)
    (Lor : ∀ p y,y∈(A.chart p).target→∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (L a) (L b)) :
    ContMDiff CutModel 𝓘(ℝ) ∞ (v.val.1:B→ℝ) := by
  classical
  intro x
  obtain ⟨i,ix,iy⟩ := T.cover x
  let p := q i
  let e := A.chart p
  have X : x∈e.source := by rw [Tq i] at ix; exact ix
  let a := (v.val.1:B→ℝ)∘e.symm
  let y₀ := e x
  have I : y₀∈interior (T.core i) := by rw [Tq i] at iy; exact iy
  let Ω : Opens SpaceModel := ⟨e.target,e.open_target⟩
  let G := D.metricAt s p
  let J := actualGraphFullJetDisplay a
  let F (i : Ix3) := actualGraphVerticalFrozenJetFlux G i.succ
  let T₀ := D.registerSameHeight s v.val.1 U P
  obtain ⟨O,into,fC,source,weak⟩ := actualFilling_the_same_compact_ADM_physical_zero_pays_the_original_full_jet_weak_law
    A D s v.val.1 U P Z p
  let H (y : SpaceModel) := T₀.writtenInducedMetric p y
  let pressure (y : SpaceModel) := T₀.writtenPressure p y
  let leading (y : SpaceModel) := actualGraphJetLeadingMatrix F J y
  have Uq (y : SpaceModel) (Y : y∈Ω) :
      (T₀.G p (T₀.read p y)).transpose=T₀.G p (T₀.read p y) := by
    change (D.metricAt s p (actualFillingNativeADMRead p y)).transpose=
      D.metricAt s p (actualFillingNativeADMRead p y)
    rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
    unfold actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p y Y,Matrix.mul_assoc]
  have hp (y : SpaceModel) (Y : y∈Ω) :
      (∀ j k,(H y)⁻¹ j k=(H y)⁻¹ k j)∧
      ∀ z : SpaceModel,z≠0→0<(∑ j : Ix3,∑ k : Ix3,(H y)⁻¹ j k*z k*z j) := by
    obtain ⟨L,R⟩ := Lor p y Y
    exact (T₀.written_induced_metric_and_inverse_physically_positive p y Y L R (Uq y Y)).2
  have price (y : SpaceModel) (Y : y∈Ω) (j k : Ix3) :
      leading y j k=Real.sqrt (H y).det*(pressure y)⁻¹*(H y)⁻¹ j k := by
    let ξ := (J y).2.2
    let z := actualAxisRepack.symm (a y,y)
    have gR : G z=T₀.G p (T₀.read p y) := by
      simp only [G,z,T₀,ActualFillingNativeADMAtlas.registerSameHeight,
        actualFillingNativeADMRead,ActualFillingNativeADMAtlas.metricAt,
        ContinuousLinearEquiv.apply_symm_apply]
    have sR : (fun j=>ξ j)=T₀.slope p (T₀.read p y) := by
      funext j
      change (J y).2.2 j=chartDirectional (endUnitAxis j) a
        (actualAxisRepack (actualFillingNativeADMRead p y)).2
      rw [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
      exact actualGraph_same_regraph_actual_slope_in_Appendix_axis a y j
    have hR : actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G z) ξ)=H y := by
      change actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G z) (fun k=>ξ k))=H y
      calc
        _=actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric
          (T₀.G p (T₀.read p y)) (T₀.slope p (T₀.read p y))) := by rw [gR,sR]
        _=H y := rfl
    have pR : stationaryGraphPressure G (fun _ k=>ξ k) z=pressure y := by
      unfold pressure ActualFillingC2RegisteredGraphData.writtenPressure stationaryGraphPressure
      rw [gR,sR]
    have Y' : (y,a y,ξ)∈O := into Y
    have Df : DifferentiableAt ℝ (F j) (y,a y,ξ) :=
      ((fC j.succ).contDiffAt (O.isOpen.mem_nhds Y')).differentiableAt (by simp)
    have h0 : 0<(H y).det := by
      change 0<(T₀.writtenInducedMetric p y).det
      rw [T₀.written_induced_det_is_same_pressure p y Y]
      exact mul_pos (neg_pos.mpr (T₀.negative p y Y)) (T₀.pressure p y Y)
    have neg : (G z).det<0 := gR.symm ▸ T₀.negative p y Y
    have sym : ((G z)⁻¹).transpose=(G z)⁻¹ := gR.symm ▸ T₀.inverseSymmetric p y Y
    have pp : 0<stationaryGraphPressure G (fun _ k=>ξ k) z := pR.symm ▸ T₀.pressure p y Y
    have hpos : 0<(actualFillingAdaptedSpatialMetric
        (actualFillingGraphShearedMetric (G z) ξ)).det := hR.symm ▸ h0
    have R := actualGraph_same_tilted_frozen_flux_gradient_symbol G y (a y) ξ j k Df neg sym pp hpos
    change leading y j k=
      Real.sqrt (actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G z) ξ)).det*
      (stationaryGraphPressure G (fun _ k=>ξ k) z)⁻¹*
      ((actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric (G z) ξ))⁻¹) j k at R
    rw [hR,pR] at R
    exact R
  have sym (y : SpaceModel) (Y : y∈Ω) (j k : Ix3) : leading y j k=leading y k j := by
    rw [price y Y j k,price y Y k j,(hp y Y).1 j k]
  have strict (y : SpaceModel) (Y : y∈Ω) (z : SpaceModel) (Z : z≠0) :
      0<(∑ j : Ix3,∑ k : Ix3,leading y j k*z k*z j) := by
    let b := Real.sqrt (H y).det*(pressure y)⁻¹
    have h : 0<(H y).det := by
      change 0<(T₀.writtenInducedMetric p y).det
      rw [T₀.written_induced_det_is_same_pressure p y Y]
      exact mul_pos (neg_pos.mpr (T₀.negative p y Y)) (T₀.pressure p y Y)
    have eq :
        (∑ j : Ix3,∑ k : Ix3,leading y j k*z k*z j)=
          b*(∑ j : Ix3,∑ k : Ix3,(H y)⁻¹ j k*z k*z j) := by
      simp only [Finset.mul_sum,price y Y]
      refine Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun k _=>?_))
      unfold b
      ring
    rw [eq]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr h) (inv_pos.mpr (T₀.pressure p y Y))) ((hp y Y).2 z Z)
  obtain ⟨r,r₀,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds I)
  let W : Opens SpaceModel := ⟨ball y₀ r,isOpen_ball⟩
  have Co : closedBall y₀ r⊆Ω := by
    intro y Y
    have K := T.core_in_target i (interior_subset (sub Y))
    rwa [Tq i] at K
  have Wo : (W : Set SpaceModel)⊆Ω := ball_subset_closedBall.trans Co
  have We : (W : Set SpaceModel)⊆interior (T.core i) := ball_subset_closedBall.trans sub
  have jc := (actualGraph_true_jet_C1_of_original_C2 Ω a (U p)).continuousOn
  have cont (j k : Ix3) : ContinuousOn (fun y=>leading y j k) Ω :=
    (((fC j.succ).fderiv_of_isOpen O.isOpen (m:=0) (by simp)).continuousOn.clm_apply
      continuousOn_const).comp jc into
  obtain ⟨ell,ell₀,_,_,_,uni⟩ := actualFilling_same_compact_buffer_uniform_ellipticity
    (closedBall y₀ r) (isCompact_closedBall _ _) leading (fun j k=>(cont j k).mono Co)
    (fun y Y=>strict y (Co Y))
  let hess (j k : Ix3) := actualFillingLocalHolderSecond (T.core i) α k j (v.val.2 i).val
  let C := ∑ j : Ix3,∑ k : Ix3,‖hess j k‖
  have C₀ : 0≤C := Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _))
  have hn (j k : Ix3) : ‖hess j k‖≤C :=
    (Finset.single_le_sum (fun k' _=>norm_nonneg (hess j k')) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun j' _=>Finset.sum_nonneg (fun k' _=>norm_nonneg (hess j' k')))
        (Finset.mem_univ j))
  have hread (j k : Ix3) (y : SpaceModel) (Y : y∈interior (T.core i)) :
      graphCoreHessian a y j k=(hess j k).val.1 ⟨y,interior_subset Y⟩ := by
    have h := (actualFilling_true_first_second_rows_of_same_normalized_holder_chart T α α₀ x₀ v i y Y).2 j k
    rw [Tq i] at h
    exact h
  have HH (j k : Ix3) : ActualGraphLocalScalarHolderBound (W : Set SpaceModel) α C
      (fun y=>graphCoreHessian a y j k) := by
    constructor
    · intro y Y
      change |graphCoreHessian a y j k|≤C
      rw [hread j k y (We Y)]
      have L := ((hess j k).val.1).norm_coe_le_norm ⟨y,interior_subset (We Y)⟩
      have l : ‖(hess j k).val.1‖≤‖hess j k‖ := by
        change _≤‖(hess j k).val‖
        rw [Prod.norm_def]
        exact le_max_left _ _
      exact ((by simpa only [Real.norm_eq_abs] using L : |(hess j k).val.1 ⟨y,interior_subset (We Y)⟩|≤
        ‖(hess j k).val.1‖).trans l).trans (hn j k)
    · intro y Y z Z
      change |graphCoreHessian a y j k-graphCoreHessian a z j k|≤C*‖y-z‖^α
      rw [hread j k y (We Y),hread j k z (We Z)]
      have L := actualGraphHolder_carries_same_holder_seminorm (T.core i) α (hess j k)
        ⟨y,interior_subset (We Y)⟩ ⟨z,interior_subset (We Z)⟩
      change _≤‖hess j k‖*(dist y z)^α at L
      rw [dist_eq_norm] at L
      exact L.trans (mul_le_mul_of_nonneg_right (hn j k) (Real.rpow_nonneg (norm_nonneg _) _))
  have base (y : SpaceModel) (Y : y∈W) : ActualGraphLocalWordHolder a 2 y := by
    obtain ⟨d,d₀,dsub⟩ := Metric.isOpen_iff.mp W.isOpen y Y
    exact actualGraph_same_C2_Holder_Hessian_starts_true_word_bootstrap a y d α C d₀ α₀ α₁ C₀
      ((U p).mono (dsub.trans Wo)) (fun j k=>actualGraph_local_Holder_mono_domain _ _ dsub α C _ (HH j k))
  have Gs : ContDiffOn ℝ ∞ (actualGraphVerticalOriginalLowerSource G) O := by
    have Eq : actualGraphVerticalOriginalLowerSource G=(fun _ : ActualGraphFullJet=>0) := funext source
    rw [Eq]
    exact contDiffOn_const
  have whole : ContDiffOn ℝ ∞ a W := by
    refine actualGraph_original_quasilinear_smooth_with_same_weak_law W O O.isOpen F
      (actualGraphVerticalOriginalLowerSource G) a ((U p).mono Wo) base
      (fun y Y=>into (Wo Y)) (fun j=>fC j.succ) Gs (fun y Y=>sym y (Wo Y)) ell ell₀ ?_ ?_
    · intro y Y z
      refine (uni y (ball_subset_closedBall Y) z).trans_eq ?_
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
    · intro φ hφ
      exact weak φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans Wo⟩
  let N := e.source∩e⁻¹' (W : Set SpaceModel)
  have No : IsOpen N := e.continuousOn.isOpen_inter_preimage e.open_source W.isOpen
  have xN : x∈N := ⟨X,mem_ball_self r₀⟩
  have hx : ContMDiffOn CutModel 𝓘(ℝ) ∞ (a∘e) N :=
    (contMDiffOn_iff_contDiffOn.mpr whole).comp ((hq p).mono inter_subset_left) inter_subset_right
  apply (hx.contMDiffAt (No.mem_nhds xN)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem X] with y Y
  change v.val.1 y=v.val.1 (e.symm (e y))
  rw [e.left_inv Y]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualFilling_the_same_original_compact_ADM_Holder_zero_is_smooth_by_its_own_physical_flux
