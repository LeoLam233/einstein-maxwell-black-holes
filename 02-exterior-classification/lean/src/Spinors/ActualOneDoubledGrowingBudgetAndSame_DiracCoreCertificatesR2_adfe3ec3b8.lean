import integration_tod3.SpinActualTheFoldedOriginalPricePaysEveryLiteralPositiveHalfNormalizedSpinDerivativeR2
import integration_tod3.SpinActualTheOneAnchoredGenuineGrowingSequenceAutomaticallyBuildsEveryFinitePhysicalCoreOnTheWholeOriginalHalf
import integration_tod3.SpinActualTheOriginalUnreflectedPhysicalBulkPaysTheNormalizedDiracDerivativeInEveryTrueNativeChart

/-!
Take the closed physical annulus from the actual growing double.
Restrict both its mass and every spin section to the same original
metric half, preserve the exact Maxwell transport and connection
prices in every chart, and use that *one* sequence on every true
interior core. There is no second correction sequence on the half.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 PairedGeometry RestHarmonic SpinClifford SpinWeak SwitchedFlux
  SpinCompactness SpinRegularization SpatialChartCovariance
open scoped Topology ContDiff Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 21000000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_same_closed_original_anchor_has_its_unchanged_physical_mass_after_restricting_the_spin_metric_half
    (F : ActualC30RMarkedSpinLift A) (U : Set M) (Uo : IsOpen U) [Nonempty U] (K : Set M)
    (Km : MeasurableSet K) (KU : K⊆U) (τ : M→ℝ) (ψ : ∀ x,F.PhysicalFiber x)
    (τs : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp : ∀ x,0<τ x) (Ψ : F.SmoothSection ψ) :
    let C := A.restrictOpen U Uo
    let F₀ := F.restrictOpenPhysical U Uo
    let K₀ := (Subtype.val : U→M) ⁻¹' K
    F₀.actualGrowingCoreUnscaledL2 (C.volume.restrict K₀) (τ ∘ Subtype.val)
      (F.restrictPhysicalSection U Uo ψ)=F.actualGrowingCoreUnscaledL2 (A.volume.restrict K) τ ψ := by
  classical
  intro C F₀ K₀
  let q := fun x=>(F.actualGrowingCoreAmplitude τ ψ x)^2
  have S := F.actual_marked_normalized_spinor_smooth τ ψ τs τp Ψ
  have qc : Continuous q :=
    (Real.continuous_sqrt.comp (F.physical_squaredNorm_continuous_from_native_tests _
      (fun p j=>(S p j).continuousOn))).pow 2
  have V := A.actual_open_subatlas_volume_is_restriction_of_same_physical_volume U Uo
  have K₀m : MeasurableSet K₀ := V.measurable Km
  have E : (A.volume.restrict U).restrict K=A.volume.restrict K := by
    ext L Lm
    rw [Measure.restrict_apply Lm,Measure.restrict_apply (Lm.inter Km),Measure.restrict_apply Lm,
      inter_eq_left.mpr (inter_subset_right.trans KU)]
  unfold ActualC30RMarkedSpinLift.actualGrowingCoreUnscaledL2 actualScalarL2Size
  apply congrArg Real.sqrt
  have Q : (fun x : U=>(F₀.actualGrowingCoreAmplitude (τ ∘ Subtype.val) (F.restrictPhysicalSection U Uo ψ) x)^2)=
      q ∘ Subtype.val :=
    funext (fun x=>congrArg (fun u : ℝ=>u^2) (F.restrictPhysicalSection_same_growing_core_amplitude U Uo τ ψ x))
  rw [Q]
  have map := integral_map V.measurable.aemeasurable
    ((qc.measurable.indicator Km).aestronglyMeasurable
      (μ:=Measure.map (Subtype.val : U→M) C.volume))
  rw [V.map_eq,integral_indicator Km,E] at map
  have X : (fun x : U=>K.indicator q x.val)=K₀.indicator (q ∘ Subtype.val) := by
    funext x
    by_cases h : x.val∈K
    · simp only [Set.indicator_of_mem h,Set.indicator_of_mem (show x∈K₀ from h),Function.comp_apply]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (show x∉K₀ from h)]
  change (∫ x, q x ∂(A.volume.restrict K))=∫ x : U,K.indicator q x.val ∂C.volume at map
  rw [X,integral_indicator K₀m] at map
  exact map.symm

theorem actual_spin_one_growing_double_price_and_its_genuine_original_annulus_construct_the_same_physical_dirac_sequence_on_every_original_open_core
    (F : ActualC30RMarkedSpinLift A) (τ : ℕ→M→ℝ) (ψ : ℕ→(∀ x,F.PhysicalFiber x))
    (τs : ∀ n,ActualC30RMarkedSpinLift.SmoothRealScalar A (τ n)) (τp : ∀ n x,0<τ n x)
    (Ψ : ∀ n,F.SmoothSection (ψ n))
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (Uc : IsPreconnected U)
    (mark : M→ℝ) (sign : ∀ x,mark x=1 ∨ mark x= -1)
    (marked : ∀ p y,y∈(A.chart p).target→F.coframe p=ᶠ[𝓝 y](fun v=>actualPhysicalOrientedSpinCoframe (mark p) (A.metric p v)))
    (t : U→ℝ) {E Z : RestActualSpatialDivergenceField (A.restrictOpen U Uo)}
    (G : ActualUnreflectedPhysicalPairedGeometry t (actualSpatialAtlasScalarCurvature A ∘ Subtype.val) E Z)
    (K : Set M) (Kc : IsCompact K) (KU : K⊆U)
    (γ : ℝ) (γ₀ : 0<γ)
    (mass : ∀ᶠ n in atTop,γ≤F.actualGrowingCoreUnscaledL2 (A.volume.restrict K) (τ n) (ψ n))
    (P : ℕ→M→ℝ) (Pm : ∀ n,Measurable (P n)) (P₀ : ∀ n x,x∈U→0≤P n x)
    (PI : ∀ n,IntegrableOn (P n) U A.volume) (PL : Tendsto (fun n=>∫ x in U,P n x ∂A.volume) atTop (𝓝 0))
    (wc : Continuous (fun x=>commonDefectWeight (G.S x))) (dc : Continuous (fun x=>defectQuadratic (G.S x)))
    (ρ : M→M) :
    let C := A.restrictOpen U Uo
    let F₀ := F.restrictOpenPhysical U Uo
    let f := fun n=>F.markedPhysicalSpinRegularizer (τ n) (ψ n)
    let R := actualSpatialAtlasScalarCurvature A
    let J := fun n=>F.markedSpinEnergyDivergenceField (τ n) (ψ n) (τs n) (τp n) (Ψ n) sm sym
    (∀ n (x : U),
       F.markedSameSpinBookCost (τ n) R (ψ n) (J n) x.val≤P n x.val ∧
       actualPhysicalTransportSquare (f n ∘ Subtype.val) E Z x≤150*P n x.val ∧
       ((f n x.val)^2+(f n (ρ x.val))^2)*defectQuadratic (G.S x)≤
         (195*commonDefectWeight (G.S x))*P n x.val) →
    ∃ W : ActualOneOriginalGrowingDiracSequence F₀,
      W.τ=(fun n=>τ n ∘ Subtype.val) ∧ W.ψ=(fun n=>F.restrictPhysicalSection U Uo (ψ n)) ∧
      (∀ n x,W.price n x=P n x.val) ∧
      ∀ x,Nonempty (ActualOneOriginalDiracSequenceCoreAt (A:=C) F₀ W G.S (actualPhysicalTransportNativeEPlus E Z) x) := by
  classical
  intro C F₀ f R J prices
  let _ : LocallyCompactSpace U := Uo.locallyCompactSpace
  let K₀ : Set U := Subtype.val ⁻¹' K
  have jc : IsCompact K₀ := actual_compact_subset_lifts_to_one_open_half U K Uo Kc KU
  have con : IsPreconnected (univ : Set U) := by
    let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp Uc
    exact isPreconnected_univ
  let W : ActualOneOriginalGrowingDiracSequence F₀ :=
    ⟨(fun n=>τ n ∘ Subtype.val),
      (fun n=>A.actual_written_scalar_remains_smooth_in_the_true_open_restricted_atlas U Uo (τ n) (τs n)),
      (fun n x=>τp n x.val),
      (fun n=>F.restrictPhysicalSection U Uo (ψ n)),
      (fun n=>F.restrictPhysicalSection_smooth_same_atlas U Uo (ψ n) (Ψ n)),
      (fun n=>P n ∘ Subtype.val),fun n=>(Pm n).comp measurable_subtype_coe⟩
  have MP := A.actual_open_subatlas_volume_is_restriction_of_same_physical_volume U Uo
  have WI (n : ℕ) : Integrable (W.price n) C.volume := MP.integrable_comp_of_integrable (PI n)
  have WL : Tendsto (fun n=>∫ x,W.price n x ∂C.volume) atTop (𝓝 0) := by
    apply PL.congr
    intro n
    have I := integral_map MP.measurable.aemeasurable
      (show AEStronglyMeasurable (P n) (Measure.map Subtype.val C.volume) from
        MP.map_eq.symm ▸ (PI n).aestronglyMeasurable)
    rw [MP.map_eq] at I
    exact I
  have anchor : ∀ᶠ n in atTop,γ≤F₀.actualGrowingCoreUnscaledL2 (C.volume.restrict K₀) (W.τ n) (W.ψ n) := by
    filter_upwards [mass] with n h
    exact h.trans_eq (actual_spin_the_same_closed_original_anchor_has_its_unchanged_physical_mass_after_restricting_the_spin_metric_half
      F U Uo K Kc.measurableSet KU (τ n) (ψ n) (τs n) (τp n) (Ψ n)).symm
  let δ := fun x : U=>195*commonDefectWeight (G.S x)
  have δc : Continuous δ := wc.const_mul 195
  have df (n : ℕ) (x : U) :
      (F₀.markedPhysicalSpinRegularizer (W.τ n) (W.ψ n) x)^2*defectQuadratic (G.S x)≤δ x*W.price n x := by
    rw [show F₀.markedPhysicalSpinRegularizer (W.τ n) (W.ψ n) x=f n x.val from
      F.restrictPhysicalSection_same_pointwise_regularizer U Uo (τ n) (ψ n) x]
    have h : 0≤defectQuadratic (G.S x) := by
      unfold defectQuadratic
      exact add_nonneg (add_nonneg (add_nonneg (G.S x).K_nonneg (norm_sq3_nonneg _))
        (norm_sq3_nonneg _)) (norm_sq3_nonneg _)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg (f n (ρ x.val)))) h).trans
      (prices n x).2.2
  let elec := actualPhysicalTransportNativeEPlus E Z
  let shift := fun (_ : U) (_ : SpaceModel)=>(0:Tangent)
  let phase := fun (_ : U) (_ : SpaceModel)=>(0:ℝ)
  let Q := fun p : U=>actualSpinSignQuaternion (mark p.val)
  have unit (p : U) : nativeSpinQNorm (Q p)=1 :=
    (actual_spin_sign_quaternion_reads_oriented_rotation (mark p.val) (sign p.val)).1
  have sy (p : U) (y : SpaceModel) (hy : y∈(C.chart p).target) (j k : Ix3) :
      C.metric p y j k=C.metric p y k j := by
    have yy : y∈A.halfWrittenTarget U p.val := A.restrictOpenChart_target U Uo p ▸ hy
    exact congrFun (congrFun (sym p.val y yy.1).symm j) k
  have po (p : U) (y : SpaceModel) (hy : y∈(C.chart p).target) (v : Tangent) (h : v≠0) :
      0<spinPhysicalQuadratic (C.metric p y) v := by
    have yy : y∈A.halfWrittenTarget U p.val := A.restrictOpenChart_target U Uo p ▸ hy
    exact pos p.val y yy.1 v h
  have eRead (p : U) (y : SpaceModel) :
      actualOriginalCorePairedFluxElectric (A:=C) G.S elec p (shift p) (phase p) y=elec p y := by
    unfold actualOriginalCorePairedFluxElectric
    exact actual_spin_reading_EPlus_with_zero_auxiliary_shift_and_phase_is_the_original_electric_input _ _
  have EC (p : U) (j : Ix3) :
      ContDiffOn ℝ ∞ (fun y=>actualOriginalCorePairedFluxElectric (A:=C) G.S elec p (shift p) (phase p) y j)
        (C.chart p).target := by
    have eq : (fun y=>actualOriginalCorePairedFluxElectric (A:=C) G.S elec p (shift p) (phase p) y j)=
        fun y=>elec p y j := funext (fun y=>congrFun (eRead p y) j)
    rw [eq]
    exact actual_spin_the_native_paired_electric_coefficient_of_the_two_true_divergence_fields_is_smooth_in_every_spatial_chart
      E Z p (sy p) (po p) j
  have energy (p : U) (n : ℕ) (y : SpaceModel) (hy : y∈(C.chart p).target) :
      actualOneOriginalPhysicalGrowingJetPrice F₀ W G.S elec shift phase Q p n y≤226*W.price n ((C.chart p).symm y) := by
    unfold actualOneOriginalPhysicalGrowingJetPrice
    dsimp only
    rw [eRead]
    exact actual_spin_the_same_folded_price_bounds_all_normalized_connection_rows_on_the_literal_original_half
      F (τ n) (ψ n) (τs n) (τp n) (Ψ n) sm sym pos U Uo mark sign marked E Z (P n)
        (fun x=>(prices n x).1) (fun x=>(prices n x).2.1) p y hy
  refine ⟨W,rfl,rfl,fun _ _=>rfl,?_⟩
  intro x
  exact actual_spin_one_positive_mass_on_one_fixed_original_shell_and_one_global_integral_account_produce_all_necessary_spatial_Dirac_core_estimates
    F₀ W G.S elec shift phase Q unit EC con K₀ jc γ γ₀ anchor (fun n x=>P₀ n x.val x.property)
      WI WL δ δc dc df 226 (by norm_num) energy x

#print axioms actual_spin_the_same_closed_original_anchor_has_its_unchanged_physical_mass_after_restricting_the_spin_metric_half
#print axioms actual_spin_one_growing_double_price_and_its_genuine_original_annulus_construct_the_same_physical_dirac_sequence_on_every_original_open_core
end
end EMClassification.Tod3.SpinEnd
