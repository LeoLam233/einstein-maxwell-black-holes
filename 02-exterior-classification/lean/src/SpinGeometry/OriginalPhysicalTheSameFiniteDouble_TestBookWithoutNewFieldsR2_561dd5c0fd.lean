import C30RSeatSpin.OriginalPhysicalTheSameCompactFilledFaceIsNullForItsActualMeasuredDoubleWithoutAnExtraSeamCover
import integration_tod3.SpinActualTheSameOriginalGaussBookIsIntegratedAgainstTheExactPhysicalVolumeOfTheTruePositiveHalf
import integration_tod3.SpinActualTheGenuineNullCompactSeamAndTheSameMetricIsometryProduceTheWholePhysicalDoubleMeasureSplit
import integration_tod3.SpinActualTheConstructedPhysicalMetricChartsAreThemselvesTheSmoothManifoldUsedByTheDiracTests
import integration_tod3.SpinActualMarkedHilbertFrames

/-! The actual filled metric double has its own Borel measure, smooth
tests and two original unreflected physical currents. The original
scalar curvature is read from the same positive atlas and its chosen
reflection, not an extra tensor or a new measure in the Dirac problem. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford RestHarmonic SpinWeak
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false

theorem the_same_actual_finite_double_and_its_one_original_Gauss_book_supply_all_measured_halves_scalar_rows_and_smooth_test_inputs
    {S Q : Type*} [TopologicalSpace S] [TopologicalSpace Q] [PreconnectedSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] [Nonempty Q] [SecondCountableTopology Q]
    {b : S→ℝ} (bc : Continuous b) (bn : ∀x,0≤b x) (compact : IsCompact {x:S|b x=0}) :
    let X := ActualSpinCompactHeightDouble b
    let s := actualSpinSignedCompactHeightDouble b
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    let U : Set X := {x|0<s x}
    let Uo : IsOpen U := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    let V : Set X := {x|s x<0}
    ∀ [SecondCountableTopology X] (e : U≃ₜ Q),
      letI : Nonempty U := ⟨e.symm Classical.ofNonempty⟩
      ∀ (A : ActualSpatialMetricAtlas X) (C : ActualSpatialMetricAtlas Q)
      (hp : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
      (hm : ∀p : U,A.metric p.val=C.metric (e p))
      (iso : ActualNativeSpatialIsometry A ρ)
      (tr : ∀ p q x,x∈(A.chart p).source→x∈(A.chart q).source→
        ContDiffAt ℝ ∞ (A.transition p q) (A.chart p x))
      (sy : ∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
      (po : ∀p y,y∈(A.chart p).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v),
      (∀p : {x:X|s x=0},∀ x∈(A.chart p.val).source,
        A.chart p.val (ρ x)=actualGraphFaceReflect (A.chart p.val x)) →
      ∀ {t R : Q→ℝ} {E Z : RestActualSpatialDivergenceField C}
        (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (G₁ : ActualHorizontalPairedFirstGeometry G),
      letI : MeasurableSpace X := borel X
      letI : BorelSpace X := ⟨rfl⟩
      letI : Nonempty X := ⟨(e.symm Classical.ofNonempty).val⟩
      letI : ChartedSpace SpaceModel X := A.actualSamePhysicalChartedSpace
      let t₀ := actualSpinThresholdFromItsOneOriginalGaussBook e t
      let R₀ := fun x=>actualNativeFullScalarCurvature (A.metric x) (A.chart x x)
      let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C hp hm E
      let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C hp hm Z
      Nonempty (ActualSpinBorelPartition A) ∧ IsManifold CutModel ∞ X ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p) (A.chart p).source) ∧
      (∀p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target) ∧
      (∀φ : X→ℝ,ContMDiff CutModel RModel ∞ φ → restActualSpatialWrittenSmooth A φ) ∧
      A.volume {x|s x=0}=0 ∧ IsOpen V ∧ Disjoint U V ∧ V=ρ '' U ∧ IsPreconnected U ∧
      closure (U∪V)=univ ∧ A.volume.restrict U+A.volume.restrict V=A.volume ∧
      MeasurePreserving ρ (A.volume.restrict U) (A.volume.restrict V) ∧
      MeasurePreserving e (A.restrictOpen U Uo).volume C.volume ∧
      (∀x∉U,t₀ x=0) ∧ (∀x,R₀ (ρ x)=R₀ x) ∧ (∀p : U,R₀ p.val=R (e p)) ∧
      ∃ G' : ActualUnreflectedPhysicalPairedGeometry (t₀ ∘ Subtype.val) (R₀ ∘ Subtype.val) E' Z',
        ∃ G₁' : ActualHorizontalPairedFirstGeometry G',∀p,
          G'.S p=G.S (e p) ∧ G'.sigma p=G.sigma (e p) ∧ G'.fE p=G.fE (e p) ∧
          G'.X p=G.X (e p) ∧ G'.db p=G.db (e p) ∧ G'.b p=G.b (e p) ∧ G₁'.K p=G₁.K (e p) := by
  classical
  intro X s ρ U Uo V scX e
  letI : Nonempty U := ⟨e.symm Classical.ofNonempty⟩
  intro A C hp hm iso tr sy po reflect t R E Z G G₁
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : Nonempty X := ⟨(e.symm Classical.ofNonempty).val⟩
  letI : ChartedSpace SpaceModel X := A.actualSamePhysicalChartedSpace
  intro t₀ R₀ E' Z'
  obtain ⟨Aman,Ab,tests⟩ :=
    A.actual_the_same_doubled_manifold_supplies_the_real_chart_inverses_and_cutoff_compatibility_without_a_new_atlas tr
  letI : IsManifold CutModel ∞ X := Aman
  have Af (p:X) : ContMDiffOn CutModel CutModel ∞ (A.chart p) (A.chart p).source :=
    contMDiffOn_chart (I:=CutModel) (x:=p)
  have null0 :=
    (the_same_actual_filled_compact_seam_supplies_its_own_finite_charts_and_has_zero_original_doubled_volume
      bc bn compact A reflect).2
  have zeroSet : {x:X|x∉U ∧ ρ x∉U}={x:X|s x=0} := by
    ext x
    change (¬0<s x ∧ ¬0< -(s x))↔s x=0
    constructor
    · rintro ⟨c,d⟩
      have hh := le_of_not_gt c
      have hh' := le_of_not_gt d
      linarith only [hh,hh']
    · intro hx
      simp [hx]
  have null : A.volume {x:X|s x=0}=0 := zeroSet ▸ null0
  have sc : Continuous s := continuous_snd.comp continuous_subtype_val
  have anti (x:X) : s (ρ x)= -s x := rfl
  have im : (fun q:Q=>(e.symm q).val) '' (univ:Set Q)=U := by
    ext x
    constructor
    · rintro ⟨q,_,rfl⟩
      exact (e.symm q).property
    · intro ux
      exact ⟨e ⟨x,ux⟩,mem_univ _,congrArg Subtype.val (e.symm_apply_apply ⟨x,ux⟩)⟩
  have pre : IsPreconnected U := by
    rw [←im]
    exact isPreconnected_univ.image _ (continuous_subtype_val.comp e.symm.continuous).continuousOn
  obtain ⟨_,vo,up,_,dis,vi,_,dense,split,mirror⟩ :=
    actual_spin_the_signed_original_double_and_its_true_isometry_produce_both_open_half_measures_and_the_dense_full_support
      s sc ρ iso anti null pre
  obtain ⟨volume,zoff,book,_⟩ :=
    actual_spin_the_true_positive_half_preserves_both_native_Gauss_currents_and_every_tested_divergence_integral
      Uo e C hp hm G G₁
  have sameScalar (p:U) : R₀ p.val=R (e p) := by
    let B := A.restrictOpen U Uo
    have f := (actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e C hp).1 p p
    change actualNativeFullScalarCurvature (B.metric p) (A.chart p.val p.val)=R (e p)
    rw [←A.restrictOpenChart_apply U Uo p p]
    change actualNativeFullScalarCurvature (A.metric p.val) (B.chart p p)=R (e p)
    rw [hm p,f]
    exact (G.curvature (e p)).symm
  exact ⟨A.actual_spin_borel_partition_nonempty,Aman,Af,Ab,tests,null,vo,dis,vi,up,dense,split,mirror,
    volume,zoff,iso.actual_own_scalar_is_reflected_metric_invariant sy po,sameScalar,book⟩

#print axioms the_same_actual_finite_double_and_its_one_original_Gauss_book_supply_all_measured_halves_scalar_rows_and_smooth_test_inputs
end
end EMClassification.Tod3.SpinEnd
