import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_SAME_LOCAL_BANACH_EQUATION_R14
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_REGISTERED_VERTICAL_LOAD
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PREPARED_TRUE_HEIGHT_BIJECTIVE_R4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PREPARED_TRUE_NONLINEAR_COEFFICIENTS_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_UNPROJECTED_LOCAL_BRANCH
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_INDUCED_POSITIVITY_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_SAME_WRITTEN_PRESSURE_SMOOTH_R3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_PARTITION_R3
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_NORMALIZED_HEIGHT_ENTERS_DOMAIN_R3
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_BANACH_R2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric Matrix ContinuousLinearMap
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak EMClassification.Tod3.ChartCovariance
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [T2Space B] [PreconnectedSpace B]
  [IsManifold CutModel ∞ B]

/-- The nonlinear scalar read at the real chart centered at each
point of the filled base. It is not a projected scalar or a mean
renormalization of the stationary graph equation. -/
def actualFillingCompactADMPhysicalResidual
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (u : B→ℝ) : B→ℝ :=
  fun p=>actualSpatialCoordinateDivergence
    (actualNativeSpatialVolumeCurrent (A.metric p)
      (actualFillingRegisteredGraphCurrent A (D.metricAt s) actualFillingNativeADMRead
        (actualFillingNativeGraphSlope A u) p)) (A.chart p p)/
    actualHorizontalChartDensity (A.metric p) (A.chart p p)

private theorem actualFillingSamePreparedCoreSmoothScalarBound
    (O : Opens SpaceModel) (z : SpaceModel) (r α : ℝ)
    (r₁ : r≤1/2) (α₀ : 0<α) (α₁ : α≤1) (D : closedBall z r⊆O)
    (f : SpaceModel→ℝ) (F : ContDiffOn ℝ ∞ f O) :
    ∃ C≥0,ActualGraphLocalScalarHolderBound (closedBall z r) α C f := by
  obtain ⟨C,C₀,P⟩ := actualGraph_Holder_coefficient_from_smooth_actual_range
    (closedBall z r) (closedBall z r) (isCompact_closedBall _ _) (convex_closedBall _ _) id f
    (fun y Y=>(F.of_le (show (1:WithTop ENat)≤∞ by simp)).contDiffAt (O.isOpen.mem_nhds (D Y)))
    α 1 α₀ α₁ zero_le_one (fun _ Y=>Y)
    (actualGraph_compact_ball_diameter_at_most_one z r r₁) (fun _ _ _ _=>by simp)
  exact ⟨C,C₀,P⟩

set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 70000000 in
/-- Open solvability at a genuine smooth spacelike zero of the
compact-filled stationary ADM family. All inverse/Schauder,
closed-core jet and Banach-algebra inputs are constructed on
the same actual induced metric and the same normalized height.
The nearby zeros are true physical zeros in the same compact
filling; upgrading their retained Holder regularity is separate. -/
theorem actualFilling_one_smooth_original_ADM_zero_owns_nearby_true_unprojected_Holder_zeros
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume] (D : ActualFillingNativeADMAtlas A)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (s : ℝ) (x₀ : B) (u : B→ᵇℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ (u:B→ℝ)) (u₀ : u x₀=0)
    (P : D.pressureAdmissible s u)
    (L : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (zero : actualFillingCompactADMPhysicalResidual A D s u=0)
    (α : ℝ) (α₀ : 0<α) (α₁ : α<1) :
    ∃ (N : Finset B) (T : ActualFillingHolderAtlas B N)
      (v : ℝ→ActualFillingNormalizedHolderDomain T α x₀),
      (∀ i,T.chart i=A.chart i.val)∧(v s).val.1=u∧Tendsto v (𝓝 s) (𝓝 (v s))∧
      ∀ᶠ t in 𝓝 s,D.pressureAdmissible t (v t).val.1 ∧
        actualFillingCompactADMPhysicalResidual A D t (v t).val.1=0 := by
  classical
  let f (p : B) : SpaceModel→ℝ := (u:B→ℝ)∘(A.chart p).symm
  have us (p : B) : ContDiffOn ℝ ∞ (f p) (A.chart p).target :=
    contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he p))
  let U₀ := D.registerSameHeight s u (fun p=>(us p).of_le (by simp)) P
  have du (p : B) (j : Ix3) : ContDiffOn ℝ ∞
      (fun y=>U₀.slope p (U₀.read p y) j) (A.chart p).target := by
    have C : ContDiffOn ℝ ∞ (chartDirectional (endUnitAxis j) (f p)) (A.chart p).target :=
      ((us p).fderiv_of_isOpen (A.chart p).open_target (m:=∞) (by simp)).clm_apply contDiffOn_const
    apply C.congr
    intro y _
    change chartDirectional (endUnitAxis j) (f p) (actualAxisRepack (actualFillingNativeADMRead p y)).2=
      chartDirectional (endUnitAxis j) (f p) y
    rw [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  let H := U₀.inducedSpatialAtlas du
  have HC (p : B) : H.chart p=A.chart p := rfl
  let w := actualFillingNativePhysicalSymbolWeight A H U₀.writtenPressure
  obtain ⟨wread,wpos,wS⟩ := U₀.physical_symbol_weight_is_same_regular (H:=H) HC hq
    (U₀.written_pressure_smooth_of_same_slope du)
  have sym (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      (U₀.G p (U₀.read p y)).transpose=U₀.G p (U₀.read p y) := by
    change (D.metricAt s p (actualFillingNativeADMRead p y)).transpose=
      D.metricAt s p (actualFillingNativeADMRead p y)
    rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
    unfold actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p y Y,Matrix.mul_assoc]
  have hpos (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      let h := H.metric p y
      (∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,h i j*v j*v i)) ∧
      (∀ i j,h⁻¹ i j=h⁻¹ j i) ∧
      ∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,h⁻¹ i j*v j*v i) := by
    dsimp only
    obtain ⟨J,JR⟩ := L p y Y
    exact U₀.written_induced_metric_and_inverse_physically_positive p y Y J JR (sym p y Y)
  have hsym (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      ∀ i j,((H.metric p y)⁻¹) i j=((H.metric p y)⁻¹) j i := (hpos p y Y).2.1
  have hell (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      ∀ v : SpaceModel,v≠0→0<(∑ i : Ix3,∑ j : Ix3,((H.metric p y)⁻¹) i j*v j*v i) :=
    (hpos p y Y).2.2
  obtain ⟨J⟩ := actualFilling_construct_prepared_same_physical_Schauder_cover
    A H HC w wS wpos he hsym hell α α₀ α₁
  obtain ⟨I,β,βS,βsupp,βone⟩ := actualFilling_physical_atlas_produces_native_finite_square_partition A
  let : Nonempty I := by
    by_contra E
    let : IsEmpty I := ⟨fun i=>E ⟨i⟩⟩
    have Z : (0:ℝ)=1 := by simpa using βone x₀
    exact zero_ne_one Z
  obtain ⟨K⟩ := actualFilling_produce_smooth_physical_solver_with_same_fixed_native_inverse
    A H HC he hq D.transitionC2 (fun i : I=>i.val) β βS βsupp βone w wS wpos hsym hell
  let T := J.core
  let X := ActualFillingNormalizedHolderDomain T α x₀
  let Y := ActualFillingNormalizedHolderRange T α (actualFillingHolderSamePhysicalMean A.volume)
  let : CompleteSpace X := actualFilling_normalized_holder_domain_complete T α x₀
  let : CompleteSpace Y := actualFilling_normalized_holder_range_complete T α
    (actualFillingHolderSamePhysicalMean A.volume)
  have ht (i : J.N) : ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source := by
    rw [J.chartRead i]
    exact hq i.val
  have scalar (i : J.N) (g : SpaceModel→ℝ) (G : ContDiffOn ℝ ∞ g (A.chart i.val).target) :
      ∃ C≥0,ActualGraphLocalScalarHolderBound (T.core i) α C g := by
    obtain ⟨r,_,rR,hr⟩ := J.coreRadius i
    have b : closedBall (A.chart i.val i.val) r⊆(A.chart i.val).target := by
      rw [←hr,←J.chartRead i]
      exact T.core_in_target i
    have r₁ : r≤1/2 := by linarith only [rR,J.Rsmall i.val]
    rw [hr]
    exact actualFillingSamePreparedCoreSmoothScalarBound
      ⟨(A.chart i.val).target,(A.chart i.val).open_target⟩ _ r α r₁ α₀ α₁.le b g G
  let E := Option (Ix3×Option Ix3)
  let jet (i : J.N) (a : E) : SpaceModel→ℝ :=
    match a with
    | none => f i.val
    | some (j,none) => graphDir (endUnitAxis j) (f i.val)
    | some (j,some k) => fun y=>graphCoreHessian (f i.val) y j k
  have J1 (i : J.N) (j : Ix3) : ContDiffOn ℝ ∞
      (graphDir (endUnitAxis j) (f i.val)) (A.chart i.val).target :=
    ((us i.val).fderiv_of_isOpen (A.chart i.val).open_target (m:=∞) (by simp)).clm_apply contDiffOn_const
  have JS (i : J.N) (a : E) : ContDiffOn ℝ ∞ (jet i a) (A.chart i.val).target := by
    rcases a with _|⟨j,_|k⟩
    · exact us i.val
    · exact J1 i j
    · exact ((J1 i k).fderiv_of_isOpen (A.chart i.val).open_target (m:=∞) (by simp)).clm_apply
        contDiffOn_const
  choose c cpos cb using (fun (a : J.N×E)=>scalar a.1 (jet a.1 a.2) (JS a.1 a.2))
  let C := ∑ a : J.N×E,c a
  have C₀ : 0≤C := Finset.sum_nonneg (fun a _=>cpos a)
  have Bjet (i : J.N) (a : E) : ActualGraphLocalScalarHolderBound (T.core i) α C (jet i a) := by
    have h : c (i,a)≤C := Finset.single_le_sum (fun b _=>cpos b) (Finset.mem_univ (i,a))
    exact ⟨fun y Y=>((cb (i,a)).1 y Y).trans h,fun y Y z Z=>
      ((cb (i,a)).2 y Y z Z).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have hu (i : J.N) : ContDiffOn ℝ 2 (u∘(T.chart i).symm) (T.chart i).target := by
    rw [J.chartRead i]
    exact (us i.val).of_le (by simp)
  have b₀ (i : J.N) : ActualGraphLocalScalarHolderBound (T.core i) α C (u∘(T.chart i).symm) := by
    rw [J.chartRead i]
    exact Bjet i none
  have b₁ (i : J.N) (j : Ix3) :
      ActualGraphLocalScalarHolderBound (T.core i) α C (graphDir (endUnitAxis j) (u∘(T.chart i).symm)) := by
    rw [J.chartRead i]
    exact Bjet i (some (j,none))
  have b₂ (i : J.N) (j k : Ix3) : ActualGraphLocalScalarHolderBound (T.core i) α C
      (fun x=>graphCoreHessian (u∘(T.chart i).symm) x j k) := by
    rw [J.chartRead i]
    exact Bjet i (some (j,some k))
  obtain ⟨a,au,_,_⟩ := actualFilling_true_normalized_height_enters_fixed_native_Holder_carrier
    T α C C₀ x₀ u u₀ hu b₀ b₁ b₂
  have radius (i : J.N) : ∃ x : SpaceModel,∃ r>0,T.core i=closedBall x r := by
    obtain ⟨r,r₀,_,hr⟩ := J.coreRadius i
    exact ⟨_,r,r₀,hr⟩
  have dense (i : J.N) : T.core i⊆closure (interior (T.core i)) := by
    obtain ⟨z,r,r₀,hr⟩ := radius i
    rw [hr]
    calc
      closedBall z r=closure (ball z r) := (closure_ball _ r₀.ne').symm
      _⊆closure (interior (closedBall z r)) := closure_mono (interior_maximal ball_subset_closedBall isOpen_ball)
  have compact (i : J.N) : IsCompact (T.core i) := by
    obtain ⟨z,r,_,hr⟩ := radius i
    rw [hr]
    exact isCompact_closedBall _ _
  have nonempty (i : J.N) : (T.core i).Nonempty := by
    obtain ⟨z,r,R,hr⟩ := radius i
    rw [hr]
    exact ⟨z,mem_closedBall_self R.le⟩
  choose coef ρ cr ρr using (fun i : J.N=>
    actualFilling_prepared_core_has_every_true_nonlinear_coefficient A H w α α₀ α₁.le J
      D.metric D.shift D.smoothMetric D.negative D.smoothShift i)
  have pressure : D.pressureAdmissible s a.val.1 := by rw [au]; exact P
  obtain ⟨F,L',S,DF,near⟩ := actualFilling_native_ADM_same_strict_local_Banach_equation
    A D T α α₀ x₀ ht he Subtype.val J.chartRead dense compact nonempty coef cr ρ ρr (s,a) pressure
  have near' : ∀ᶠ z in 𝓝 (s,a),((F z).val.1:B→ℝ)=(S z).residual ∧
      (S z).G=D.metricAt z.1 ∧ (S z).read=actualFillingNativeADMRead ∧
      (S z).slope=actualFillingNativeGraphSlope A z.2.val.1 :=
    near.mono (fun _ h=>⟨h.1,h.2.2⟩)
  have base := near'.self_of_nhds.2
  have hs (p : B) (y : SpaceModel) (_ : y∈(A.chart p).target) :
      H.metric p y=actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric
        ((S (s,a)).G p ((S (s,a)).read p y))
        (WithLp.toLp 2 ((S (s,a)).slope p ((S (s,a)).read p y)))) := by
    simpa only [base.1,base.2.1,base.2.2,au] using
      (show H.metric p y=actualFillingAdaptedSpatialMetric (actualFillingGraphShearedMetric
        (D.metricAt s p (actualFillingNativeADMRead p y))
        (actualFillingNativeGraphSlope A u p (actualFillingNativeADMRead p y))) from rfl)
  have ws (p : B) (y : SpaceModel) (HY : y∈(A.chart p).target) :
      w ((A.chart p).symm y)=Real.sqrt (H.metric p y).det/Real.sqrt (A.metric p y).det*
        (stationaryGraphPressure ((S (s,a)).G p) ((S (s,a)).slope p) ((S (s,a)).read p y))⁻¹ := by
    rw [base.1,base.2.1,base.2.2,au]
    exact wread p y HY
  have E' := actualFilling_native_registered_vertical_partial_reads_same_linear_load
    A H HC D he D.transitionC2 w wS T Subtype.val J.chartRead ht α α₀ x₀
    (actualFillingHolderSamePhysicalMean A.volume) F L' s a DF S near' hs ws
  let dU : X→L[ℝ]Y := L'.comp (ContinuousLinearMap.inr ℝ ℝ X)
  have load : ∀ b : X,ActualFillingSameChartLinearLoad T
      (fun i=>actualFillingNativeWrittenPrincipal A H w i.val)
      (fun i=>actualFillingNativeWrittenDrift A H w i.val)
      (fun i=>actualHorizontalChartDensity (A.metric i.val)) b.val.1 (dU b).val.1 := E'
  have bij : Bijective dU := actualFilling_native_prepared_derivative_is_bijective_without_extra_inverse
    A H HC he hq D.transitionC2 w wS wpos hell α α₀ α₁.le J K x₀ dU load
  let R (z : ℝ×X) := actualFillingCompactADMPhysicalResidual A D z.1 z.2.val.1
  have same : ∀ᶠ z in 𝓝 (s,a),((F z).val.1:B→ℝ)=R z ∧ D.pressureAdmissible z.1 z.2.val.1 := by
    filter_upwards [near] with z h
    refine ⟨h.1.trans ?_,h.2.1⟩
    funext x
    simpa only [R,actualFillingCompactADMPhysicalResidual,h.2.2.1,h.2.2.2.1,h.2.2.2.2] using
      (S z).residual_reads_actual_written x x (A.memSource x)
  have R₀ : R (s,a)=0 := by
    change actualFillingCompactADMPhysicalResidual A D s a.val.1=0
    rw [au]
    exact zero
  let value : Y→B→ℝ := fun b=>b.val.1
  have inj : Injective value := by
    intro b c eq
    exact actualFilling_same_Holder_range_function_injective T α
      (actualFillingHolderSamePhysicalMean A.volume) b c (fun x=>congrFun eq x)
  obtain ⟨v,va,vC,sol⟩ := actualFilling_local_branch_retains_true_unprojected_residual
    F L' value rfl inj R (fun z=>D.pressureAdmissible z.1 z.2.val.1) s a DF bij same R₀
  refine ⟨J.N,T,v,J.chartRead,?_,?_,sol⟩
  · rw [va,au]
  · rw [va]
    exact vC

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualFillingCompactADMPhysicalResidual
#print axioms EMClassification.Tod4.actualFilling_one_smooth_original_ADM_zero_owns_nearby_true_unprojected_Holder_zeros
