import _native_ldh_flux_15.C30RSeatFluxTheTrueADMSpheresAreCofinalForTheActualGrowingWeakLaw
import _native_ldh_flux_15.C30RSeatFluxActualWholeSphereOutgoingLaw
import integration_tod3.SpinActualOneGenuineGrowingTraceAndTheOriginalPhysicalRadialMaxwellRemainderCloseAllItsTrueEndRims

/-! C30R §§8.4, 9.1: all angular values are restrictions of the
same growing spinor and the same regularizer. Compact corrections
are absent on the positive far rim and the entire opposite far
rim is literally off the support of this spinor. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Metric MeasureTheory Matrix Tod4 RestHarmonic SpinClifford SpinEnd SpinRegularization PairedGeometry Recovery ChartCovariance EMClassification.PairedFlux
open scoped Topology Manifold ContDiff Matrix BigOperators ENNReal
noncomputable section
set_option autoImplicit false

variable {M Q I J : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace SpaceModel M] [Fintype J] {A : ActualSpatialMetricAtlas M}

omit [ChartedSpace SpaceModel M] [Fintype J] in
theorem actual_growing_rim_view_of_a_true_spin_regularizer_is_continuous_on_an_entire_ADM_sphere
    (k : OpenPartialHomeomorph Q SpaceModel) (inc : Q → M) (ic : Continuous inc)
    (F : ActualC30RMarkedSpinLift A) (ψ : ∀ x, F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    (τ : M → ℝ) (τc : Continuous τ) (r : ℝ)
    (inside : ∀ angle : GraphUnitSphere, r • angle.val ∈ k.target) :
    Continuous (fun angle : GraphUnitSphere =>
      F.markedPhysicalSpinRegularizer τ ψ (inc (k.symm (r • angle.val)))) := by
  let y := fun angle : GraphUnitSphere => r • angle.val
  have yc : Continuous y := by
    have vc : Continuous (fun u : GraphUnitSphere => (u.val : SpaceModel)) := continuous_subtype_val
    exact (continuous_const : Continuous (fun _ : GraphUnitSphere => r)).smul vc
  have q : Continuous (k.symm ∘ y) := continuousOn_univ.mp
    (k.symm.continuousOn.comp yc.continuousOn (fun angle _ => inside angle))
  have N := F.physical_squaredNorm_continuous_from_native_tests ψ
    (fun p j => (Ψ p j).continuousOn)
  have c : Continuous (F.markedPhysicalSpinRegularizer τ ψ) :=
    Real.continuous_sqrt.comp (Real.continuous_sqrt.comp (N.add (τc.pow 2)))
  exact c.comp (ic.comp q)

private theorem actual_growing_rim_fourth_root_square_differs_from_the_same_nonnegative_seed_by_at_most_tau
    {a τ : ℝ} (ap : 0 ≤ a) (tp : 0 ≤ τ) :
    0 ≤ (SpinRegularization.f (a ^ 2) τ) ^ 2 - a ∧
      (SpinRegularization.f (a ^ 2) τ) ^ 2 - a ≤ τ := by
  rw [source_f_square]
  have hs := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg τ))
  have lower := Real.le_sqrt_of_sq_le (show a ^ 2 ≤ a ^ 2 + τ ^ 2 by
    linarith only [sq_nonneg τ])
  refine ⟨sub_nonneg.mpr lower, ?_⟩
  by_contra! bad
  have gt : a + τ < Real.sqrt (a ^ 2 + τ ^ 2) := by linarith only [bad]
  have Z := mul_pos (sub_pos.mpr gt)
    (add_pos_of_pos_of_nonneg ((add_nonneg ap tp).trans_lt gt) (add_nonneg ap tp))
  nlinarith only [hs, Z, mul_nonneg ap tp]

theorem actual_growing_rim_positive_seed_after_its_own_compact_correction_has_the_true_uniform_mass_amplitude_and_continuous_whole_sphere
    (D : ActualSpinEndHeightCover M J) (i : J) (k : OpenPartialHomeomorph Q SpaceModel)
    (inc : Q → M) (ic : Continuous inc) (R : ℝ)
    (cof : ∀ y : SpaceModel, R ≤ ‖y‖ → y ∈ k.target ∧
      inc (k.symm y) ∈ D.tail i ∧ D.depth i (inc (k.symm y)) = Real.log ‖y‖)
    (F : ActualC30RMarkedSpinLift A) (ψ₀ η : ∀ x, F.PhysicalFiber x)
    (Ψ : F.SmoothSection (F.sectionAdd ψ₀ η))
    (K : Set M) (Kc : IsCompact K) (ηK : F.sectionSupport η ⊆ K)
    (n : ℕ) (c : ℝ) (cp : 0 < c) (L : SpaceModel → ℝ)
    (Lp : ∀ y : SpaceModel, R ≤ ‖y‖ → 0 ≤ L y)
    (seed : ∀ y : SpaceModel, R ≤ ‖y‖ →
      F.squaredNorm (ψ₀ (inc (k.symm y))) = (c * L y) ^ 2)
    {base : Filter I} (r : I → ℝ) (rFar : Tendsto r base atTop) :
    let y := fun j : I × GraphUnitSphere => r j.1 • j.2.val
    let q := fun j => inc (k.symm (y j))
    let τ := actualOriginalGrowingTau D n
    let v := F.markedPhysicalSpinRegularizer τ (F.sectionAdd ψ₀ η) ∘ q
    (∀ᶠ l in base, Continuous (fun angle => v (l, angle))) ∧
      Tendsto (fun j => (v j) ^ 2 - c * L (y j)) (base ×ˢ (⊤ : Filter GraphUnitSphere)) (𝓝 0) := by
  intro y q τ v
  let b := base ×ˢ (⊤ : Filter GraphUnitSphere)
  have τc : Continuous τ := continuous_const.mul (NNReal.continuous_coe.comp D.markedWeight_continuous)
  have lim := actual_growing_rim_full_ADM_spheres_land_uniformly_in_the_same_marked_end D i k inc R cof r rFar
  have htop : Tendsto (D.height ∘ q) b atTop :=
    (actual_spin_the_true_total_height_escapes_on_each_individual_original_end D i).comp lim
  have small : Tendsto (τ ∘ q) b (𝓝 0) :=
    (actual_spin_the_regularization_of_the_true_end_height_vanishes_at_every_original_infinite_face D i n).comp lim
  obtain ⟨B, hB⟩ := (Kc.image D.height_smooth.continuous).bddAbove
  have Rbig : Tendsto (fun j => ‖y j‖) b atTop :=
    the_actual_radii_of_the_whole_original_coordinate_spheres_escape_uniformly_in_all_physical_sphere_labels r rFar
  constructor
  · filter_upwards [rFar.eventually_gt_atTop (max R 0)] with l hl
    refine actual_growing_rim_view_of_a_true_spin_regularizer_is_continuous_on_an_entire_ADM_sphere
      k inc ic F _ Ψ τ τc (r l) (fun angle => (cof _ ?_).1)
    have hω : ‖angle.val‖ = 1 := by simpa only [dist_zero_right] using mem_sphere.mp angle.property
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ((le_max_right _ _).trans_lt hl), hω, mul_one]
    exact (le_max_left _ _).trans hl.le
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
      (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [htop.eventually_gt_atTop B, Rbig.eventually_ge_atTop R] with j deeper hj
    have off : q j ∉ F.sectionSupport η := fun h =>
      (not_le_of_gt deeper) (hB ⟨q j, ηK h, rfl⟩)
    have eq := actual_marked_sectionAdd_agrees_off_real_compact_correction F ψ₀ η off
    change |(SpinRegularization.f (F.squaredNorm (F.sectionAdd ψ₀ η (q j))) (τ (q j))) ^ 2 -
      c * L (y j)| ≤ τ (q j)
    rw [eq, seed _ hj]
    obtain ⟨low, high⟩ :=
      actual_growing_rim_fourth_root_square_differs_from_the_same_nonnegative_seed_by_at_most_tau
        (mul_nonneg cp.le (Lp _ hj))
        (actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n (q j)).le
    rwa [abs_of_nonneg low]

/-- On the double take both amplitudes from one section. Only the
field-free reflection of its argument is used; the Maxwell field
and the original positive end require no reflected extension. -/
theorem actual_growing_rim_pair_on_the_double_has_the_true_uniform_mass_amplitudes_on_every_original_complete_ADM_sphere
    (D : ActualSpinEndHeightCover M J) (i : J) (k : OpenPartialHomeomorph Q SpaceModel)
    (inc : Q → M) (ic : Continuous inc) (R : ℝ)
    (cof : ∀ y : SpaceModel, R ≤ ‖y‖ → y ∈ k.target ∧
      inc (k.symm y) ∈ D.tail i ∧ D.depth i (inc (k.symm y)) = Real.log ‖y‖)
    (U : Set M) (iU : D.tail i ⊆ U) (ρ : M → M) (ρc : Continuous ρ)
    (side : ∀ x ∈ U, ρ x ∉ U) (height : ∀ x ∈ U, D.height (ρ x) = D.height x)
    (F : ActualC30RMarkedSpinLift A) (ψ₀ η : ∀ x, F.PhysicalFiber x)
    (Ψ : F.SmoothSection (F.sectionAdd ψ₀ η))
    (K : Set M) (Kc : IsCompact K) (ηK : F.sectionSupport η ⊆ K) (supp : F.sectionSupport ψ₀ ⊆ U)
    (n : ℕ) (c : ℝ) (cp : 0 < c) (L : SpaceModel → ℝ)
    (Lp : ∀ y : SpaceModel, R ≤ ‖y‖ → 0 ≤ L y)
    (seed : ∀ y : SpaceModel, R ≤ ‖y‖ →
      F.squaredNorm (ψ₀ (inc (k.symm y))) = (c * L y) ^ 2)
    {base : Filter I} (r : I → ℝ) (rFar : Tendsto r base atTop) :
    let y := fun j : I × GraphUnitSphere => r j.1 • j.2.val
    let q := fun j => inc (k.symm (y j))
    let τ := actualOriginalGrowingTau D n
    let f := F.markedPhysicalSpinRegularizer τ (F.sectionAdd ψ₀ η)
    let v := f ∘ q
    let w := f ∘ ρ ∘ q
    (∀ᶠ l in base, Continuous (fun angle => v (l, angle)) ∧ Continuous (fun angle => w (l, angle))) ∧
      Tendsto (fun j => (v j) ^ 2 - c * L (y j)) (base ×ˢ (⊤ : Filter GraphUnitSphere)) (𝓝 0) ∧
      Tendsto (fun j => (w j) ^ 2) (base ×ˢ (⊤ : Filter GraphUnitSphere)) (𝓝 0) := by
  intro y q τ f v w
  let b := base ×ˢ (⊤ : Filter GraphUnitSphere)
  have τc : Continuous τ := continuous_const.mul (NNReal.continuous_coe.comp D.markedWeight_continuous)
  obtain ⟨vc, vb⟩ :=
    actual_growing_rim_positive_seed_after_its_own_compact_correction_has_the_true_uniform_mass_amplitude_and_continuous_whole_sphere
      D i k inc ic R cof F ψ₀ η Ψ K Kc ηK n c cp L Lp seed r rFar
  have lim : Tendsto q b (D.markedEndFilter i) :=
    actual_growing_rim_full_ADM_spheres_land_uniformly_in_the_same_marked_end D i k inc R cof r rFar
  have small : Tendsto (τ ∘ q) b (𝓝 0) :=
    (actual_spin_the_regularization_of_the_true_end_height_vanishes_at_every_original_infinite_face D i n).comp lim
  have htop : Tendsto (D.height ∘ q) b atTop :=
    (actual_spin_the_true_total_height_escapes_on_each_individual_original_end D i).comp lim
  have onSide : ∀ᶠ j in b, q j ∈ U := lim.eventually
    ((D.eventually_on_same_marked_end i _).2 ⟨0, fun x hx _ => iU hx⟩)
  refine ⟨?_, vb, ?_⟩
  · filter_upwards [vc, rFar.eventually_gt_atTop (max R 0)] with l vl hl
    refine ⟨vl, actual_growing_rim_view_of_a_true_spin_regularizer_is_continuous_on_an_entire_ADM_sphere
      k (ρ ∘ inc) (ρc.comp ic) F _ Ψ τ τc (r l) (fun angle => (cof _ ?_).1)⟩
    have hω : ‖angle.val‖ = 1 := by simpa only [dist_zero_right] using mem_sphere.mp angle.property
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ((le_max_right _ _).trans_lt hl), hω, mul_one]
    exact (le_max_left _ _).trans hl.le
  · obtain ⟨B, hB⟩ := (Kc.image D.height_smooth.continuous).bddAbove
    apply small.congr'
    filter_upwards [htop.eventually_gt_atTop B, onSide] with j high jU
    have hK : ρ (q j) ∉ K := fun hk =>
      (not_le_of_gt high) (hB ⟨ρ (q j), hk, height (q j) jU⟩)
    have off : ρ (q j) ∉ F.sectionSupport η := fun h => hK (ηK h)
    have offSeed : ρ (q j) ∉ F.sectionSupport ψ₀ := fun h => side (q j) jU (supp h)
    have z : F.sectionAdd ψ₀ η (ρ (q j)) = F.realZero (ρ (q j)) :=
      (actual_marked_sectionAdd_agrees_off_real_compact_correction F ψ₀ η off).trans
        (not_ne_iff.mp (fun h => offSeed (subset_closure h)))
    have same : τ (ρ (q j)) = τ (q j) := by
      change actualOriginalGrowingEpsilon n * actualPhysicalSpinWeight (D.height (ρ (q j))) =
        actualOriginalGrowingEpsilon n * actualPhysicalSpinWeight (D.height (q j))
      rw [height (q j) jU]
    change τ (q j) =
      (SpinRegularization.f (F.squaredNorm (F.sectionAdd ψ₀ η (ρ (q j)))) (τ (ρ (q j)))) ^ 2
    rw [z, F.squaredNorm_realZero, source_f_square, zero_add,
      Real.sqrt_sq (actual_spin_the_original_growing_weight_on_the_same_end_is_everywhere_positive D n (ρ (q j))).le]
    exact same.symm

#print axioms actual_growing_rim_view_of_a_true_spin_regularizer_is_continuous_on_an_entire_ADM_sphere
#print axioms actual_growing_rim_positive_seed_after_its_own_compact_correction_has_the_true_uniform_mass_amplitude_and_continuous_whole_sphere
#print axioms actual_growing_rim_pair_on_the_double_has_the_true_uniform_mass_amplitudes_on_every_original_complete_ADM_sphere


section PhysicalOutgoing
variable {P S : Type*} [TopologicalSpace P] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel P] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ P] [IsManifold CutModel ∞ S]

/-- The nonlinear missing inputs of the whole-sphere comparison
are the true final height's slope and the physical seed on its
chosen end. The switch amplitudes are computed, not supplied. -/
theorem actual_original_final_section_and_the_same_growing_spinor_before_any_compact_limit_pay_the_complete_integrated_outgoing_law_in_both_the_one_sided_and_the_folded_case
    (H:ClassificationInput (M:=P) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<D.sameADMMass) (σ:(OrbitSpace H.flow H.outside)→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (a:(OrbitSpace H.flow H.outside)) (θ:ℝ)
    {t R:(OrbitSpace H.flow H.outside)→ℝ} {E Z:RestActualSpatialDivergenceField C} (G:ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (K:(OrbitSpace H.flow H.outside)→M3) (η:(p:P)→TVec p)
    (book:∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H D σ C θ q (G.S q) (K q) (G.fE q) (G.X q) (G.db q) (G.b q))
    {R₀:ℝ} (k₀:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (view:C.chart a=k₀ ∨ C.chart a=knActualReflectedPhysicalOrbitChart k₀)
    (target:k₀.target={y|R₀<‖y‖}) (cofinal:D.productRadius≤R₀)
    (cut:∀y∈k₀.target,(D.product (0,k₀.symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    {base : Filter I} (r : I → ℝ) (rFar : Tendsto r base atTop)
    (B c : ℝ) (cp : 0 < c)
    (endH : ActualSpinEndHeightCover M J) (i : J)
    (inc : (OrbitSpace H.flow H.outside) → M) (ic : Continuous inc) (Rfar : ℝ)
    (cof : ∀ y : SpaceModel, Rfar ≤ ‖y‖ → y ∈ k₀.target ∧
      inc (k₀.symm y) ∈ endH.tail i ∧ endH.depth i (inc (k₀.symm y)) = Real.log ‖y‖)
    (F : ActualC30RMarkedSpinLift A) (ψ₀ η₀ : ∀ x, F.PhysicalFiber x)
    (Ψ : F.SmoothSection (F.sectionAdd ψ₀ η₀))
    (K₀ : Set M) (Kc : IsCompact K₀) (ηK : F.sectionSupport η₀ ⊆ K₀) (n : ℕ)
    (reflect : Option (M → M))
    (realCopy : ∀ ρ, reflect = some ρ → Continuous ρ ∧ ∃ U : Set M,
      endH.tail i ⊆ U ∧ (∀ x ∈ U, ρ x ∉ U) ∧ (∀ x ∈ U, endH.height (ρ x) = endH.height x) ∧
      F.sectionSupport ψ₀ ⊆ U) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let N:=fun q=> -met (κ q) (η (κ q)) (D.a⁻¹ • H.T (κ q))
    let k:=k₀
    let f:=base ×ˢ (⊤:Filter GraphUnitSphere)
    let y:=fun j:I×GraphUnitSphere=>r j.1 • j.2.val
    let q:=fun j=>k.symm (y j)
    let g:=originalSelectedHarmonicMetric C k
    let Q₁:=fun j=>(originalSelectedHarmonicTriad C k (y j)).transpose
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let E₀:=fun z=>D.A.toPhysicalChart.ernst ψ (restTimeWrittenSlice τ z)
    let L:=fun z=>Real.sqrt (-D.A.toPhysicalChart.metric (restTimeWrittenSlice τ z) 0 0/Complex.normSq (SwitchedFlux.actualWeakErnstU E₀ z))
    let spin := F.markedPhysicalSpinRegularizer (actualOriginalGrowingTau endH n) (F.sectionAdd ψ₀ η₀)
    let v := fun j : I × GraphUnitSphere => spin (inc (q j))
    let w := match reflect with
      | none => (fun _ : I × GraphUnitSphere => (0 : ℝ))
      | some ρ => (fun j => spin (ρ (inc (q j))))
    let V:=fun z=> (-(L z)⁻¹) • (fun i:Ix3=>met (κ (k.symm z)) (D.a⁻¹ • H.T (κ (k.symm z)))
      (mfderiv NativeSpaceModel STModel (κ∘k.symm) z (endUnitAxis i)))
    let ν:=fun j:I×GraphUnitSphere=>actualC30RLiteralOriginalSphereGaussNormal C k (r j.1) j.2
    let frame:=fun j:I×GraphUnitSphere=>actualC30RWholeCoordinateSphereFrame j.2
    let area:=fun j=>‖y j‖^2*restMassNativeSphereTangentGramArea (g (y j)) (frame j)
    let d:=fun j=>dot3 (Q₁ j *ᵥ ν j) (actualNativeFrameD g L (y j))
    let err:=fun j=>dot3 (ν j) (testCurrent (G.S (q j)) (G.fE (q j)) (G.X (q j)) (G.b (q j)) (v j) (w j))-
      2*(c*d j)
    let m:Measure GraphUnitSphere:=(volume : Measure SpaceModel).toSphere
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    ContMDiff CutModel STModel ∞ σ →
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart p) (C.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart p).symm (C.chart p).target) →
    (∀p z,z∈(C.chart p).target→∀i j,C.metric p z i j=C.metric p z j i) →
    (∀p z,z∈(C.chart p).target→∀x:Tangent,x≠0→0<spinPhysicalQuadratic (C.metric p z) x) →
    (∀p,met (κ p) (η (κ p)) (η (κ p))= -1) →
    (∀p,∀u:TangentSpace CutModel p,met (κ p) (η (κ p)) (mfderiv CutModel STModel κ p u)=0) →
    (∀p,0<N p) → (∀p,(G.S p).n=N p) →
    restActualSpatialWrittenSmooth C t →
    (∀ᶠj in f,∀i,|V (y j) i|≤B*‖D.sameADMMass⁻¹ • y j‖^(-(2:ℝ)+1/24)) →
    (∀ z : SpaceModel, Rfar ≤ ‖z‖ → F.squaredNorm (ψ₀ (inc (k.symm z))) = (c * L z) ^ 2) →
    (∀ᶠj in f,(G.S (q j)).t*((v j)^2+(w j)^2)≤(v j)^2-(w j)^2) ∧
      Tendsto err f (𝓝 0) ∧ Tendsto area f (𝓝 (D.sameADMMass^2)) ∧
      (∀ᶠi in base,Integrable (fun angle=>area (i,angle)*err (i,angle)) m) ∧
      Tendsto (fun i=>∫ angle,area (i,angle)*err (i,angle) ∂m) base (𝓝 0) := by
  letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro κ met N k f y q g Q₁ ψ E₀ L spin v w V ν frame area d err m kc ki ss ce ci hs hp unit orth npos nslot ts rate seed
  have nonneg : ∀ z : SpaceModel, Rfar ≤ ‖z‖ → 0 ≤ L z := fun _ _ => Real.sqrt_nonneg _
  have amp :
      (∀ᶠ l in base, Continuous (fun angle => v (l, angle)) ∧ Continuous (fun angle => w (l, angle))) ∧
        Tendsto (fun j => (v j) ^ 2 - c * L (y j)) f (𝓝 0) ∧
        Tendsto (fun j => (w j) ^ 2) f (𝓝 0) := by
    cases reflect with
    | none =>
      obtain ⟨vc, vb⟩ :=
        actual_growing_rim_positive_seed_after_its_own_compact_correction_has_the_true_uniform_mass_amplitude_and_continuous_whole_sphere
          endH i k inc ic Rfar cof F ψ₀ η₀ Ψ K₀ Kc ηK n c cp L nonneg seed r rFar
      refine ⟨vc.mono (fun _ h => ⟨h, continuous_const⟩), vb, ?_⟩
      simpa only [w, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (tendsto_const_nhds : Tendsto (fun _ : I × GraphUnitSphere => (0 : ℝ)) f (𝓝 0))
    | some ρ =>
      obtain ⟨ρc, U, hU, side, height, supp⟩ := realCopy ρ rfl
      exact actual_growing_rim_pair_on_the_double_has_the_true_uniform_mass_amplitudes_on_every_original_complete_ADM_sphere
        endH i k inc ic Rfar cof U hU ρ ρc side height F ψ₀ η₀ Ψ K₀ Kc ηK supp n c cp L nonneg seed r rFar
  exact the_original_final_section_pays_the_entire_scalar_flux_comparison_on_its_actual_complete_ADM_spheres_with_their_true_measure_and_normals
    H D mp σ sec C a θ G K η book k₀ view target cofinal cut r rFar v w B c cp
    kc ki ss ce ci hs hp unit orth npos nslot ts amp.1 rate amp.2.1 amp.2.2

#print axioms actual_original_final_section_and_the_same_growing_spinor_before_any_compact_limit_pay_the_complete_integrated_outgoing_law_in_both_the_one_sided_and_the_folded_case
end PhysicalOutgoing
end
end EMClassification.Tod3.C30RSeatFlux
