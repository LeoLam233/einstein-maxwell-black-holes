import C30RTod5TheSamePhysicalHarmonicTailsGiveAFillingFlatFrameAndNoSpuriousTimeNormalizationR3
import C30RTod5TheRealBlendedAnnulusKeepsItsOwnModelClockUsingOnlyThePhysicalRelativeDriftErrorR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}

/-- Exact change from the old harmonic rest time to the actual
original matched clock of the same physical product. No new
angular origin, stationary field, or flat metric is chosen. -/
theorem c30rTod5_the_actual_original_clock_and_the_same_harmonic_time_give_exactly_the_same_native_metric_columns
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) :
    let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    let G := restMassActualNativeSpacetimeTensorPull
      (fun z=>(restMassActualProductChartRead D.product e 1 z).val) H.g
    let F := restMassActualNativeSpacetimeTensorPull
      (fun z=>(restMassActualProductChartRead D.product e D.a⁻¹ z).val) H.g
    let c : Ix4→ℝ := Fin.cases D.a (fun _=>1)
    ∀ (t : ℝ) (x : SpaceModel),x∈e.target→∀ i j : Ix4,
      G (restTimeWrittenSlice t x) i j=c i*c j*F (restTimeWrittenSlice (D.a*t) x) i j := by
  intro inst he G F c t x X i j
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := inst
  let s := fun z=>(restMassActualProductChartRead D.product e D.a⁻¹ z).val
  let b := fun z=>(restMassActualProductChartRead D.product e 1 z).val
  let o : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) 0
  let V := ContinuousLinearMap.toSpanSingleton ℝ (eAxis 0)
  let L : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
    ContinuousLinearMap.id ℝ SpaceTimeModel+(D.a-1) • (V.comp o)
  have eval (z : SpaceTimeModel) : L z=z+((D.a-1)*z 0) • eAxis 0 := by
    change z+(D.a-1) • (z 0 • eAxis 0)=_
    rw [smul_smul]
  have axis (j : Ix4) (i : Ix4) : eAxis j i=if i=j then 1 else 0 := by
    classical
    simp [eAxis]
  have Ltime (z : SpaceTimeModel) : (L z) 0=D.a*z 0 := by
    rw [eval]
    change z 0+((D.a-1)*z 0)*eAxis 0 0=_
    rw [axis]
    simp only [if_true,mul_one]
    ring
  have p₀ : restActualGraphProjection (eAxis 0)=0 := by
    rw [rest_mass_actual_harmonic_true_graph_projection_eq_spatial]
    exact norm_original_actual_rest_density_spatialCL_zero
  have Lx (z : SpaceTimeModel) : restActualGraphProjection (L z)=restActualGraphProjection z := by
    rw [eval,map_add,map_smul,p₀,smul_zero,add_zero]
  have Laxis (j : Ix4) : L (eAxis j)=c j • eAxis j := by
    classical
    cases j using Fin.cases with
    | zero =>
      rw [eval,axis]
      simp only [if_true,mul_one,c,Fin.cases_zero]
      calc
        _=(1:ℝ) • eAxis 0+(D.a-1) • eAxis 0 := by rw [one_smul]
        _=_ := by rw [←add_smul,show (1:ℝ)+(D.a-1)=D.a by ring]
    | succ j =>
      change L (eAxis j.succ) = (1:ℝ) • eAxis j.succ
      rw [eval,axis,if_neg (Fin.succ_ne_zero j).symm,mul_zero,zero_smul,add_zero,one_smul]
  have same : b=s ∘ (L : SpaceTimeModel→SpaceTimeModel) := by
    funext z
    change (D.product (1*z 0,e.symm (restActualGraphProjection z))).val=
      (D.product (D.a⁻¹*(L z) 0,e.symm (restActualGraphProjection (L z)))).val
    simp only [Ltime,Lx,←mul_assoc,inv_mul_cancel₀ D.a0.ne',one_mul]
  let z := restTimeWrittenSlice t x
  have z0 : z 0=t := by
    change (t • eAxis 0+restSpatialToSpaceTime x) 0=t
    simp [eAxis,restSpatialToSpaceTime,restSpatialToSpaceTimeLinear]
  have Lz : L z=restTimeWrittenSlice (D.a*t) x := by
    rw [eval,z0]
    change restTimeWrittenSlice t x+((D.a-1)*t) • eAxis 0=_
    rw [rest_mass_actual_written_time_translate_axis_exact,show t+(D.a-1)*t=D.a*t by ring]
  have qX : restActualGraphProjection (L z)∈e.target := by
    rw [Lx,show z=restTimeWrittenSlice t x from rfl,rest_actual_graph_projection_slice]
    exact X
  have ss : ContMDiffOn NativeSpaceTimeModel STModel ∞ s (restActualGraphProjection ⁻¹' e.target) :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
      (rest_mass_actual_product_chart_read_smooth D.product e D.a⁻¹ D.productSmooth he)
  have so : IsOpen (restActualGraphProjection ⁻¹' e.target) :=
    e.open_target.preimage restActualGraphProjection.continuous
  have sd : MDifferentiableAt NativeSpaceTimeModel STModel s (L z) :=
    (ss.contMDiffAt (so.mem_nhds qX)).mdifferentiableAt (by simp)
  have LC : HasMFDerivAt NativeSpaceTimeModel NativeSpaceTimeModel L z L := L.hasFDerivAt.hasMFDerivAt
  let T := mfderiv NativeSpaceTimeModel STModel s (L z)
  have der (k : Ix4) :
      mfderiv NativeSpaceTimeModel STModel b z (eAxis k)=c k • T (eAxis k) := by
    have Dq := ((sd.hasMFDerivAt.comp z LC).mfderiv)
    change mfderiv NativeSpaceTimeModel STModel (s ∘ (L : SpaceTimeModel→SpaceTimeModel)) z=T.comp L at Dq
    rw [same,Dq]
    change T (L (eAxis k))=c k • T (eAxis k)
    rw [Laxis]
    exact T.map_smul _ _
  have E : b z=s (L z) := congrFun same z
  have p : G z i j=c i*c j*F (L z) i j := by
    change H.g (b z) (mfderiv NativeSpaceTimeModel STModel b z (eAxis i))
      (mfderiv NativeSpaceTimeModel STModel b z (eAxis j))=
      c i*c j*H.g (s (L z)) (T (eAxis i)) (T (eAxis j))
    rw [der i,der j,E]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rwa [Lz] at p

/-- The actual matched-clock direction through the physical
outer annulus stays timelike for every value of the *same*
interpolation to its flat model. The old harmonic normalization
is transported to the actual original time before blending. -/
theorem c30rTod5_the_one_true_harmonic_outer_annulus_has_its_own_unrotated_timelike_filling_direction
    (D : RestActualOriginalPhysicalEndReceipt H τ) (R : ℝ) (RD : D.cutRadius≤R) (RP : D.productRadius≤R)
    (e : OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (et : e.target={y | R<‖y‖})
    (cut : ∀ y∈e.target,(D.product (0,e.symm y)).val=
        restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y)) :
    let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    ∃ R₁≥R,∀ x : SpaceModel,R₁<‖x‖→∀ t χ : ℝ,χ∈Icc (0:ℝ) 1→
      let G := restMassActualNativeSpacetimeTensorPull
        (fun z=>(restMassActualProductChartRead D.product e 1 z).val) H.g (restTimeWrittenSlice t x)
      let M := c30rTod5ActualTimeSpatialBlock (-D.a^2) (1:Matrix Ix3 Ix3 ℝ)
      G.det<0 ∧ (G⁻¹) 0 0<0 ∧
      actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G M χ) (eAxis 0) (eAxis 0)<0 := by
  intro inst he
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := inst
  let M := c30rTod5ActualTimeSpatialBlock (-D.a^2) (1:Matrix Ix3 Ix3 ℝ)
  have sq : 0<D.a^2 := sq_pos_of_pos D.a0
  have idp (v : Ix3→ℝ) (V : v≠0) : 0<spinPhysicalQuadratic (1:Matrix Ix3 Ix3 ℝ) v := by
    classical
    have hn : ∃ i,v i≠0 := by
      by_contra! h
      exact V (funext h)
    obtain ⟨i,I⟩ := hn
    have val : spinPhysicalQuadratic (1:Matrix Ix3 Ix3 ℝ) v=∑ k : Ix3,v k^2 := by
      unfold spinPhysicalQuadratic
      apply Finset.sum_congr rfl
      intro k _
      simp [Matrix.one_apply,pow_two,ite_mul,mul_ite]
    rw [val]
    exact (sq_pos_of_ne_zero I).trans_le (Finset.single_le_sum (fun k _=>sq_nonneg (v k)) (Finset.mem_univ i))
  have g0 := c30rTod5_positive_ADM_collar_slots_supply_the_original_tensor_its_exact_Lorentz_frame
    (D.a^2) (1:Matrix Ix3 Ix3 ℝ) 0 0 sq Matrix.transpose_one idp
  have no : actualFillingADMShiftMatrix M 0 0=M := by
    have z : rankTerm (fun _ : Ix4=>(0:ℝ)) actualFillingADMTimeCovector=0 := by
      ext i j
      simp [rankTerm_slot]
    simp only [actualFillingADMShiftMatrix,actualRankMetric,actualRankA,zero_mul,one_smul,div_one,z,
      add_zero,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  change (actualFillingADMShiftMatrix M 0 0).det<0∧
    (actualFillingADMShiftMatrix M 0 0).transpose=actualFillingADMShiftMatrix M 0 0∧
    ((actualFillingADMShiftMatrix M 0 0)⁻¹) 0 0= -1/(D.a^2)∧_ at g0
  rw [no] at g0
  have clock : (M⁻¹) 0 0<0 := by rw [g0.2.2.1]; exact div_neg_of_neg_of_pos (by norm_num) sq
  have T : actualFillingPair4 M (eAxis 0) (eAxis 0)<0 := by
    rw [c30rTod5_true_written_pair_on_basis_columns]
    exact neg_lt_zero.mpr sq
  obtain ⟨ε,ε₀,test⟩ := c30rTod5_one_true_scaled_model_margin_pays_the_actual_filled_annulus_path
    (univ : Set Unit) isCompact_univ (fun _=>M) (fun _=>eAxis 0) continuousOn_const continuousOn_const
    (fun _ _=>⟨g0.1,g0.2.1,clock,g0.2.2.2⟩) (fun _ _=>T)
  let F := restMassActualNativeSpacetimeTensorPull
    (fun z=>(restMassActualProductChartRead D.product e D.a⁻¹ z).val) H.g
  obtain ⟨B,B₀,S,RS,U⟩ :=
    c30rTod5_the_actual_original_harmonic_retained_outer_end_pays_its_flat_metric_and_first_slots_in_one_physical_stationary_tube
      D R RD RP e et cut he
  let c : Ix4→ℝ := Fin.cases D.a (fun _=>1)
  let C₀ := max 1 D.a
  have cp (i : Ix4) : 0<c i := by cases i using Fin.cases <;> simp [c,D.a0]
  have cb (i : Ix4) : c i≤C₀ := by
    cases i using Fin.cases
    · exact le_max_right _ _
    · exact le_max_left _ _
  have C₀p : 0<C₀ := zero_lt_one.trans_le (le_max_left _ _)
  let R₁ := max S (max 1 (C₀^2*B/ε))
  refine ⟨R₁,RS.trans (le_max_left _ _),?_⟩
  intro x xR t χ χI G
  have xS : S<‖x‖ := (le_max_left _ _).trans_lt xR
  have xt : x∈e.target := by rw [et]; exact RS.trans_lt xS
  have xp : 0<‖x‖ := (zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right S _))).trans xR
  have h₀ : C₀^2*B/ε<‖x‖ := ((le_max_right 1 _).trans (le_max_right S _)).trans_lt xR
  have hx : C₀^2*(B/‖x‖)<ε := by
    have Q := (div_lt_iff₀ ε₀).mp h₀
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ xp).mpr (by linarith only [Q])
  have flat (i j : Ix4) : M i j=c i*c j*originalRestFlatMetric i j := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · change -D.a^2=D.a*D.a*(-1)
      ring
    · simp [M,c,c30rTod5ActualTimeSpatialBlock,originalRestFlatMetric,(Fin.succ_ne_zero _).symm]
    · simp [M,c,c30rTod5ActualTimeSpatialBlock,originalRestFlatMetric,Fin.succ_ne_zero]
    · rename_i i j
      simp [M,c,c30rTod5ActualTimeSpatialBlock,rest_original_flat_spatial_slot,Matrix.one_apply]
  have Gp (i j : Ix4) : G i j=c i*c j*F (restTimeWrittenSlice (D.a*t) x) i j :=
    c30rTod5_the_actual_original_clock_and_the_same_harmonic_time_give_exactly_the_same_native_metric_columns
      D e he t x xt i j
  have e₀ (i j : Ix4) : |G i j-M i j|≤C₀^2*(B/‖x‖) := by
    rw [Gp,flat,←mul_sub,abs_mul,abs_of_pos (mul_pos (cp i) (cp j)),pow_two]
    have P := ((U x xS (D.a*t)).2.2.1 i j).1
    exact mul_le_mul (mul_le_mul (cb i) (cb j) (cp j).le C₀p.le) P (abs_nonneg _) (mul_nonneg C₀p.le C₀p.le)
  have Dm : dist G M<ε := by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ hx
    apply (Matrix.norm_le_iff (mul_nonneg (sq_nonneg C₀) (div_nonneg B₀ xp.le))).mpr
    intro i j
    simpa only [Matrix.sub_apply,Real.norm_eq_abs] using e₀ i j
  exact test () (mem_univ ()) G χ χI Dm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_clock_and_the_same_harmonic_time_give_exactly_the_same_native_metric_columns
#print axioms EMClassification.Tod4.c30rTod5_the_one_true_harmonic_outer_annulus_has_its_own_unrotated_timelike_filling_direction
