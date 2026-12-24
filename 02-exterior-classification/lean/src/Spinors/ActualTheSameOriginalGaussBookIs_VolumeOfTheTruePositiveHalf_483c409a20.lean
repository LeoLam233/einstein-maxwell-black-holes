import integration_tod3.SpinActualTheActualPositiveHalfRetainsItsOriginalGaussBookInEveryLiteralNativeChart
import integration_tod3.SpinActualRestrictedPhysicalVolume

/-! The actual old spatial volume is exactly the pushforward of the
genuine positive-half measure under its fixed physical section
identification, not just equivalent to it. Both transferred Gauss
divergences are therefore paired with the same compact tests and the
same measure before and after folding. This does not extend either
physical field across a compact face. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace N] [BorelSpace N] [Nonempty N] [SecondCountableTopology N]
  {U : Set M} (Uo : IsOpen U) [Nonempty U] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_literal_original_chart_identification_preserves_exactly_the_whole_old_Gauss_volume
    (e : U≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (c : ∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (h : ∀ p : U,A.metric p.val=C.metric (e p)) :
    MeasurePreserving e (A.restrictOpen U Uo).volume C.volume := by
  let B := A.restrictOpen U Uo
  obtain ⟨forward,_,_,source⟩ :=
    actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e C c
  have em : MeasurableEmbedding e := e.measurableEmbedding
  let W (p : U) := (B.chart p).source
  have P (p : U) {D : Set U} (Dm : MeasurableSet D) (sub : D⊆W p) :
      B.volume D=C.volume (e '' D) := by
    have Im : MeasurableSet (e '' D) := em.measurableSet_image.mpr Dm
    have In : e '' D⊆(C.chart (e p)).source := by
      rintro _ ⟨x,hx,rfl⟩
      have q := sub hx
      change x∈(B.chart p).source at q
      rwa [source p] at q
    rw [B.actual_spatial_volume_read_in_writing p Dm sub,C.actual_spatial_volume_read_in_writing (e p) Im In]
    have img : B.chart p '' D=C.chart (e p) '' (e '' D) := by
      rw [image_image]
      exact image_congr (fun x _=>forward p x)
    rw [img]
    have d : B.metric p=C.metric (e p) := h p
    simp only [ActualSpatialMetricAtlas.writtenVolume,d]
  have wo (p : U) : IsOpen (W p) := (B.chart p).open_source
  have cover : univ⊆⋃ p,W p := fun x _=>mem_iUnion.mpr ⟨x,B.memSource x⟩
  obtain ⟨f,fc⟩ := isLindelof_univ.indexed_countable_subcover W wo cover
  have exactSet (D : Set U) (Dm : MeasurableSet D) : B.volume D=C.volume (e '' D) := by
    obtain ⟨L,Lm,sub,disj,union⟩ := rayFlux_disjoint_borel_pieces D (W ∘ f) Dm
      (fun n=>(wo (f n)).measurableSet) (fun x _=>fc (mem_univ x))
    have iM (n : ℕ) : MeasurableSet (e '' L n) := em.measurableSet_image.mpr (Lm n)
    have disjoint : Pairwise (Disjoint on fun n=>e '' L n) := by
      intro i j ne
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
      exact Set.disjoint_left.mp (disj ne) hx ((em.injective eq) ▸ hy)
    calc
      _=B.volume (⋃ n,L n) := by rw [union]
      _=∑' n,B.volume (L n) := measure_iUnion disj Lm
      _=∑' n,C.volume (e '' L n) := tsum_congr (fun n=>P (f n) (Lm n) (sub n))
      _=C.volume (e '' D) := by rw [←measure_iUnion disjoint iM,←image_iUnion,union]
  refine ⟨em.measurable,?_⟩
  ext D Dm
  change Measure.map e B.volume D=C.volume D
  rw [Measure.map_apply em.measurable Dm,exactSet _ (em.measurable Dm),
    Set.image_preimage_eq_inter_range,Set.range_eq_univ.mpr e.surjective,inter_univ]

theorem actual_spin_the_true_positive_half_preserves_both_native_Gauss_currents_and_every_tested_divergence_integral
    (e : U≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (c : ∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (h : ∀ p : U,A.metric p.val=C.metric (e p)) {t R : N→ℝ} {E Z : RestActualSpatialDivergenceField C}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (G₁ : ActualHorizontalPairedFirstGeometry G) :
    let B := A.restrictOpen U Uo
    let t₀ := actualSpinThresholdFromItsOneOriginalGaussBook e t
    let R₀ := fun x=>actualNativeFullScalarCurvature (A.metric x) (A.chart x x)
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C c h E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C c h Z
    MeasurePreserving e B.volume C.volume ∧
    (∀ x∉U,t₀ x=0) ∧
    (∃ G' : ActualUnreflectedPhysicalPairedGeometry (t₀ ∘ Subtype.val) (R₀ ∘ Subtype.val) E' Z',
      ∃ G₁' : ActualHorizontalPairedFirstGeometry G',
        ∀ p,G'.S p=G.S (e p) ∧ G'.sigma p=G.sigma (e p) ∧ G'.fE p=G.fE (e p) ∧
          G'.X p=G.X (e p) ∧ G'.db p=G.db (e p) ∧ G'.b p=G.b (e p) ∧ G₁'.K p=G₁.K (e p)) ∧
    ∀ f : N→ℝ,
      (∫ p : U,f (e p)*E'.divergence p ∂B.volume)=(∫ p : N,f p*E.divergence p ∂C.volume) ∧
      (∫ p : U,f (e p)*Z'.divergence p ∂B.volume)=(∫ p : N,f p*Z.divergence p ∂C.volume) := by
  intro B t₀ R₀ E' Z'
  have m := actual_spin_the_literal_original_chart_identification_preserves_exactly_the_whole_old_Gauss_volume Uo e C c h
  obtain ⟨z,k⟩ := actual_spin_the_true_positive_half_Gauss_geometry_uses_the_doubled_Ricci_and_its_own_original_threshold_without_another_scalar e C c h G G₁
  refine ⟨m,z,k,?_⟩
  intro f
  exact ⟨m.integral_comp e.measurableEmbedding (fun p=>f p*E.divergence p),
    m.integral_comp e.measurableEmbedding (fun p=>f p*Z.divergence p)⟩

variable [Nonempty M]

theorem actual_spin_a_test_integrated_on_the_true_open_half_reads_exactly_its_original_Gauss_volume_even_as_a_double_integral
    (e : U≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (c : ∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (h : ∀ p : U,A.metric p.val=C.metric (e p)) (f : N→ℝ) :
    let f₀ : M→ℝ := by
      classical
      exact fun x=>if hx : x∈U then f (e ⟨x,hx⟩) else 0
    (∫ x in U,f₀ x ∂A.volume)=(∫ p : N,f p ∂C.volume) := by
  classical
  intro f₀
  let B := A.restrictOpen U Uo
  have m := actual_spin_the_literal_original_chart_identification_preserves_exactly_the_whole_old_Gauss_volume Uo e C c h
  have n := A.actual_open_subatlas_volume_is_restriction_of_same_physical_volume U Uo
  calc
    _=(∫ x : U,f₀ x.val ∂B.volume) :=
      (n.integral_comp (MeasurableEmbedding.subtype_coe Uo.measurableSet) f₀).symm
    _=(∫ x : U,f (e x) ∂B.volume) := integral_congr_ae (ae_of_all _ (fun x=>dite_eq_left x.property))
    _=_ := m.integral_comp e.measurableEmbedding f

#print axioms actual_spin_the_literal_original_chart_identification_preserves_exactly_the_whole_old_Gauss_volume
#print axioms actual_spin_the_true_positive_half_preserves_both_native_Gauss_currents_and_every_tested_divergence_integral
#print axioms actual_spin_a_test_integrated_on_the_true_open_half_reads_exactly_its_original_Gauss_volume_even_as_a_double_integral
end
end EMClassification.Tod3.SpinEnd
