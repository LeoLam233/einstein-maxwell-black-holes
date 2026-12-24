import integration_tod3.SpinActualTheSameOriginalHorizontalGaussBookAndKillingDerivativesGenerateTheNativeThresholdFirstJet
import integration_tod3.SpinActualRestrictedPhysicalLift

/-! The physical double uses the original horizontal chart at each
strictly original point. The two currents, all Gauss quantities and
both measured Killing derivatives consequently retain exactly their
original written expressions on the true open half. The metric atlas
is constructed from these charts, not used to reselect Maxwell. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

def actualSpinOriginalChartInThePositiveHalf
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (e : U ≃ₜ N)
    (C : ActualSpatialMetricAtlas N) (p : U) : OpenPartialHomeomorph M SpaceModel :=
  (ActualSpatialMetricAtlas.restrictOpenInclusion U Uo).symm.trans
    (e.toOpenPartialHomeomorph.trans (C.chart (e p)))

theorem actual_spin_the_original_positive_chart_keeps_its_whole_written_target
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (e : U ≃ₜ N)
    (C : ActualSpatialMetricAtlas N) (p : U) :
    (actualSpinOriginalChartInThePositiveHalf U Uo e C p).target=(C.chart (e p)).target := by
  change (e.toOpenPartialHomeomorph.trans (C.chart (e p))).target ∩
    (e.toOpenPartialHomeomorph.trans (C.chart (e p))).symm ⁻¹'
      (ActualSpatialMetricAtlas.restrictOpenInclusion U Uo).source=(C.chart (e p)).target
  have I : (ActualSpatialMetricAtlas.restrictOpenInclusion U Uo).source=univ :=
    Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
  rw [I,preimage_univ,inter_univ,OpenPartialHomeomorph.trans_target]
  simp

theorem actual_spin_the_original_positive_chart_contains_its_actual_center
    (U : Set M) (Uo : IsOpen U) [Nonempty U] (e : U ≃ₜ N)
    (C : ActualSpatialMetricAtlas N) (p : U) :
    p.val∈(actualSpinOriginalChartInThePositiveHalf U Uo e C p).source := by
  let I := ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
  have i : I p=p.val := ActualSpatialMetricAtlas.restrictOpenInclusion_apply U Uo p
  have ps : p∈I.source := by
    change p∈(Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U→M)).source
    rw [Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source]
    exact mem_univ p
  have pe : I.symm p.val=p := by
    rw [←i]
    exact I.left_inv ps
  change p.val∈I.target ∩ I.symm ⁻¹'(e.toOpenPartialHomeomorph.trans (C.chart (e p))).source
  refine ⟨?_,?_⟩
  · rw [←i]
    exact I.map_source ps
  · change I.symm p.val∈(e.toOpenPartialHomeomorph.trans (C.chart (e p))).source
    rw [pe,OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _,C.memSource (e p)⟩

variable {U : Set M} {Uo : IsOpen U} [Nonempty U]

theorem actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart
    {A : ActualSpatialMetricAtlas M} (e : U ≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (c : ∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p) :
    let B := A.restrictOpen U Uo
    (∀ p x : U,B.chart p x=C.chart (e p) (e x)) ∧
    (∀ (p : U) y,e ((B.chart p).symm y)=(C.chart (e p)).symm y) ∧
    (∀ p : U,(B.chart p).target=(C.chart (e p)).target) ∧
    ∀ p : U,(B.chart p).source=e ⁻¹'(C.chart (e p)).source := by
  intro B
  let I := ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
  have isrc : I.source=univ := Uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
  have itgt : I.target=U := ActualSpatialMetricAtlas.restrictOpenInclusion_target U Uo
  have ileft (p : U) : I.symm (I p)=p := I.left_inv (isrc.symm ▸ mem_univ p)
  have src (p : U) : (e.toOpenPartialHomeomorph.trans (C.chart (e p))).source=e ⁻¹'(C.chart (e p)).source := by
    rw [OpenPartialHomeomorph.trans_source]
    simp
  refine ⟨?_,?_,?_,?_⟩
  · intro p x
    change A.chart p.val (I x)=_
    rw [c p]
    change C.chart (e p) (e (I.symm (I x)))=_
    rw [ileft]
  · intro p y
    change e (I.symm ((A.chart p.val).symm y))=_
    rw [c p]
    change e (I.symm (I (e.symm ((C.chart (e p)).symm y))))=_
    rw [ileft,e.apply_symm_apply]
  · intro p
    change (I.trans (A.chart p.val)).target=_
    rw [OpenPartialHomeomorph.trans_target,c p,
      actual_spin_the_original_positive_chart_keeps_its_whole_written_target U Uo e C p,itgt]
    ext y
    change (y∈(C.chart (e p)).target ∧ (I (e.symm ((C.chart (e p)).symm y)))∈U) ↔
      y∈(C.chart (e p)).target
    refine ⟨And.left,fun hy=>⟨hy,?_⟩⟩
    rw [ActualSpatialMetricAtlas.restrictOpenInclusion_apply]
    exact (e.symm ((C.chart (e p)).symm y)).property
  · intro p
    change (I.trans (A.chart p.val)).source=_
    rw [OpenPartialHomeomorph.trans_source,isrc,univ_inter,c p]
    ext x
    change (I x∈I.target ∧ I.symm (I x)∈(e.toOpenPartialHomeomorph.trans (C.chart (e p))).source) ↔ _
    rw [ileft,src]
    exact ⟨And.right,fun h=>⟨I.map_source (isrc.symm ▸ mem_univ x),h⟩⟩

def actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf
    {A : ActualSpatialMetricAtlas M} (e : U ≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (c : ∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (h : ∀ p : U,A.metric p.val=C.metric (e p)) (E : RestActualSpatialDivergenceField C) :
    RestActualSpatialDivergenceField (A.restrictOpen U Uo) := by
  let B := A.restrictOpen U Uo
  have reg := actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e C c
  have f := reg.1
  have g := reg.2.1
  have t := reg.2.2.1
  have s := reg.2.2.2
  have H (p : U) : B.metric p=C.metric (e p) := h p
  have tr (p q : U) :
      (fun y=>B.chart q ((B.chart p).symm y))=(fun y=>C.chart (e q) ((C.chart (e p)).symm y)) := by
    funext y
    rw [f,g]
  refine {
    vector := fun p=>E.vector (e p)
    divergence := E.divergence ∘ e
    divContinuous := E.divContinuous.comp e.continuous
    smooth := ?_
    changes := ?_
    actual_div := ?_ }
  · intro p
    change ContDiffOn ℝ ∞ (E.vector (e p)) (B.chart p).target
    rw [t]
    exact E.smooth (e p)
  · intro p q x hx
    change x∈(B.chart p).source ∧ x∈(B.chart q).source at hx
    obtain ⟨hp,hq⟩ := hx
    rw [s] at hp hq
    change fderiv ℝ (fun y=>B.chart q ((B.chart p).symm y)) (B.chart p x)
      (E.vector (e p) (B.chart p x))=E.vector (e q) (B.chart q x)
    rw [tr,f p x,f q x]
    exact E.changes (e p) (e q) (e x) ⟨hp,hq⟩
  · intro p y hy
    change y∈(B.chart p).target at hy
    rw [t] at hy
    change (∑ i : Ix3,normCutSpatialPartial
      (fun z=>actualHorizontalChartDensity (B.metric p) z*E.vector (e p) z i) y i)=
        actualHorizontalChartDensity (B.metric p) y*E.divergence (e ((B.chart p).symm y))
    rw [H,g]
    exact E.actual_div (e p) y hy

theorem actual_spin_one_original_Gauss_book_and_both_Killing_rows_transfer_literally_to_the_genuine_open_half
    {A : ActualSpatialMetricAtlas M} (e : U ≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (c : ∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (h : ∀ p : U,A.metric p.val=C.metric (e p)) {t R : N→ℝ} {E Z : RestActualSpatialDivergenceField C}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (G₁ : ActualHorizontalPairedFirstGeometry G) :
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C c h E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C c h Z
    ∃ G' : ActualUnreflectedPhysicalPairedGeometry (t ∘ e) (R ∘ e) E' Z',
      ∃ G₁' : ActualHorizontalPairedFirstGeometry G',
        (∀ p,G'.S p=G.S (e p) ∧ G'.sigma p=G.sigma (e p) ∧ G'.fE p=G.fE (e p) ∧
          G'.X p=G.X (e p) ∧ G'.db p=G.db (e p) ∧ G'.b p=G.b (e p) ∧ G₁'.K p=G₁.K (e p)) := by
  intro E' Z'
  let B := A.restrictOpen U Uo
  obtain ⟨f,g,w,_⟩ := actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e C c
  have H (p : U) : B.metric p=C.metric (e p) := h p
  let G' : ActualUnreflectedPhysicalPairedGeometry (t ∘ e) (R ∘ e) E' Z' := {
    S := G.S ∘ e
    fE := G.fE ∘ e
    X := G.X ∘ e
    db := G.db ∘ e
    b := G.b ∘ e
    divE := G.divE ∘ e
    divc := G.divc ∘ e
    sigma := G.sigma ∘ e
    sign := fun p=>G.sign (e p)
    threshold := fun p=>G.threshold (e p)
    curvature := fun p=>by
      change R (e p)=actualNativeFullScalarCurvature (B.metric p) (B.chart p p)
      rw [H,f]
      exact G.curvature (e p)
    electric := fun p=>by
      change (E.vector (e p) (B.chart p p)).ofLp=
        (actualSpinFrame (B.metric p (B.chart p p))).mulVec (EStar (G.S (e p)) (G.fE (e p)) (G.b (e p)))
      rw [H,f]
      exact G.electric (e p)
    rotation := fun p=>by
      change (Z.vector (e p) (B.chart p p)).ofLp=
        (actualSpinFrame (B.metric p (B.chart p p))).mulVec (cross3 (G.X (e p)) (G.S (e p)).c)
      rw [H,f]
      exact G.rotation (e p)
    mix := fun p=>G.mix (e p)
    dbExact := fun p=>G.dbExact (e p)
    divExact := fun p=>G.divExact (e p)
    divCurvatureZero := fun p=>G.divCurvatureZero (e p)
    electricStarDiv := fun p=>G.electricStarDiv (e p)
    GaussSame := fun p=>G.GaussSame (e p) }
  have written (u : N→ℝ) (p : U) : (u ∘ e) ∘ (B.chart p).symm=u ∘ (C.chart (e p)).symm := by
    funext y
    change u (e ((B.chart p).symm y))=u ((C.chart (e p)).symm y)
    rw [g]
  let G₁' : ActualHorizontalPairedFirstGeometry G' := {
    K := G₁.K ∘ e
    Ksym := fun p=>G₁.Ksym (e p)
    Ktrace := fun p=>G₁.Ktrace (e p)
    Ksq := fun p=>G₁.Ksq (e p)
    pSmooth := fun p=>by
      change ContDiffOn ℝ ∞ (((fun q=>(G.S q).p) ∘ e) ∘ (B.chart p).symm) (B.chart p).target
      rw [written,w]
      exact G₁.pSmooth (e p)
    nSmooth := fun p=>by
      change ContDiffOn ℝ ∞ (((fun q=>(G.S q).n) ∘ e) ∘ (B.chart p).symm) (B.chart p).target
      rw [written,w]
      exact G₁.nSmooth (e p)
    potential := fun p=>by
      change actualNativeFrameD (B.metric p) (((fun q=>(G.S q).p) ∘ e) ∘ (B.chart p).symm)
        (B.chart p p)=_
      rw [H,written,f]
      exact G₁.potential (e p)
    lapse := fun p=>by
      change actualNativeFrameD (B.metric p) (((fun q=>(G.S q).n) ∘ e) ∘ (B.chart p).symm)
        (B.chart p p)=_
      rw [H,written,f]
      exact G₁.lapse (e p) }
  exact ⟨G',G₁',fun _=>⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

def actualSpinThresholdFromItsOneOriginalGaussBook (e : U ≃ₜ N) (t : N→ℝ) (x : M) : ℝ := by
  classical
  exact if hp : x∈U then t (e ⟨x,hp⟩) else 0

theorem actual_spin_the_true_positive_half_Gauss_geometry_uses_the_doubled_Ricci_and_its_own_original_threshold_without_another_scalar
    {A : ActualSpatialMetricAtlas M} (e : U ≃ₜ N) (C : ActualSpatialMetricAtlas N)
    (c : ∀ p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (h : ∀ p : U,A.metric p.val=C.metric (e p)) {t R : N→ℝ} {E Z : RestActualSpatialDivergenceField C}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z) (G₁ : ActualHorizontalPairedFirstGeometry G) :
    let t₀ := actualSpinThresholdFromItsOneOriginalGaussBook e t
    let R₀ := fun x=>actualNativeFullScalarCurvature (A.metric x) (A.chart x x)
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C c h E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C c h Z
    (∀ x∉U,t₀ x=0) ∧
    ∃ G' : ActualUnreflectedPhysicalPairedGeometry (t₀ ∘ Subtype.val) (R₀ ∘ Subtype.val) E' Z',
      ∃ G₁' : ActualHorizontalPairedFirstGeometry G',
        ∀ p,G'.S p=G.S (e p) ∧ G'.sigma p=G.sigma (e p) ∧ G'.fE p=G.fE (e p) ∧
          G'.X p=G.X (e p) ∧ G'.db p=G.db (e p) ∧ G'.b p=G.b (e p) ∧ G₁'.K p=G₁.K (e p) := by
  classical
  intro t₀ R₀ E' Z'
  have tx : t₀ ∘ Subtype.val=t ∘ e := by
    funext p
    change (if hp : p.val∈U then t (e ⟨p.val,hp⟩) else 0)=t (e p)
    rw [dite_eq_left p.property]
  have rx : R₀ ∘ Subtype.val=R ∘ e := by
    funext p
    let B := A.restrictOpen U Uo
    have f := (actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e C c).1 p p
    change actualNativeFullScalarCurvature (B.metric p) (A.chart p.val p.val)=R (e p)
    rw [←A.restrictOpenChart_apply U Uo p p]
    change actualNativeFullScalarCurvature (A.metric p.val) (B.chart p p)=R (e p)
    rw [h p,f]
    exact (G.curvature (e p)).symm
  refine ⟨fun x hx=>dite_eq_right hx,?_⟩
  rw [tx,rx]
  exact actual_spin_one_original_Gauss_book_and_both_Killing_rows_transfer_literally_to_the_genuine_open_half
    e C c h G G₁

#print axioms actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart
#print axioms actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf
#print axioms actual_spin_one_original_Gauss_book_and_both_Killing_rows_transfer_literally_to_the_genuine_open_half
#print axioms actual_spin_the_true_positive_half_Gauss_geometry_uses_the_doubled_Ricci_and_its_own_original_threshold_without_another_scalar
end
end EMClassification.Tod3.SpinEnd
