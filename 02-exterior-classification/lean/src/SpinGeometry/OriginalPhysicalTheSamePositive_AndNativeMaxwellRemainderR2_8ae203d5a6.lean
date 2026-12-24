import integration_tod3.SpinActualAnInvolutivePhysicalIsometryTransportsOnlyTheOriginalSpatialObserverWithNoChoiceOfChart
import integration_tod3.SpinActualTheActualPositiveHalfRetainsItsOriginalGaussBookInEveryLiteralNativeChart
import integration_tod3.SpinActualGrowingRimPhysicalLimit
import integration_tod3.SpinActualPhysicalEndHeight
import integration_tod3.SpinActualNativeConformalFrame
import integration_tod3.SpinActualNativeAsymptoticConnection
import integration_tod3.SpinActualNativeSquaredAmplitudePropagation

/-! At infinity the positive part of the physical double is the original marked
harmonic chart, not a second Maxwell source. The amplitude need only agree as a
germ. The metric jet, radial coefficient, and weighted vector error then use
the same two original currents in the actual Dirac frame. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {X Q I : Type*} [TopologicalSpace X] [TopologicalSpace Q]

set_option maxHeartbeats 9000000 in
theorem the_actual_unrotated_native_EPlus_on_the_true_positive_half_is_the_single_original_Maxwell_vector_in_its_literal_chart
    (A : ActualSpatialMetricAtlas X) (C : ActualSpatialMetricAtlas Q)
    (U : Set X) (Uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q)
    (chart : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (gram : ∀p : U,A.metric p.val=C.metric (e p))
    (smooth : ∀a b,ContDiffOn ℝ ∞ (A.transition a b) (A.spinOverlap a b))
    (E Z : RestActualSpatialDivergenceField C) (p : U) :
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z
    ∀y∈(A.chart p.val).target,
      actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl X) U Uo E' Z' p.val y =
        actualPhysicalTransportNativeEPlus E Z (e p) y := by
  classical
  intro E' Z' y yt
  let c := A.chart p.val
  have orig : c.symm y=(e.symm ((C.chart (e p)).symm y)).val := by
    change (A.chart p.val).symm y=_
    rw [chart p]
    change ActualSpatialMetricAtlas.restrictOpenInclusion U Uo (e.symm ((C.chart (e p)).symm y))=_
    exact ActualSpatialMetricAtlas.restrictOpenInclusion_apply U Uo _
  have u : (Homeomorph.refl X) (c.symm y)∈U := by
    change c.symm y∈U
    rw [orig]
    exact (e.symm ((C.chart (e p)).symm y)).property
  have src : (Homeomorph.refl X) (c.symm y)∈c.source := c.map_target yt
  let x : U := ⟨(Homeomorph.refl X) (c.symm y),u⟩
  have R : (c ∘ Homeomorph.refl X ∘ c.symm)=ᶠ[𝓝 y](id : SpaceModel→SpaceModel) := by
    filter_upwards [c.open_target.mem_nhds yt] with w hw
    exact c.right_inv hw
  have dj : fderiv ℝ (c ∘ Homeomorph.refl X ∘ c.symm) y=ContinuousLinearMap.id ℝ SpaceModel :=
    R.fderiv_eq.trans (fderiv_id (𝕜:=ℝ) (x:=y))
  have cy : c (c.symm y)=y := c.right_inv yt
  have half : (A.restrictOpen U Uo).chart p x=y :=
    (A.restrictOpenChart_apply U Uo p x).trans cy
  have F := actual_native_EPlus_in_the_chosen_half_uses_the_forward_image_of_the_single_original_vector
    A (Homeomorph.refl X) (actual_identity_spatial_isometry_from_its_own_smooth_metric_transitions A smooth)
    (fun _=>rfl) U Uo E' Z' p.val p y yt u src
  change _=(actualSpinCoframe (A.metric p.val y)).mulVec
    (fderiv ℝ (c ∘ Homeomorph.refl X ∘ c.symm) (c (c.symm y))
      (actualPhysicalTransportEPlusVector E' Z' p ((A.restrictOpen U Uo).chart p x))).ofLp at F
  rw [F,cy,dj,ContinuousLinearMap.id_apply,half,gram p]
  rfl

variable [ChartedSpace SpaceModel X] [Fintype I]

set_option maxHeartbeats 13000000 in
theorem the_true_original_harmonic_book_and_same_positive_amplitude_supply_the_literal_doubled_ADM_metric_jet_radial_price_and_vanishing_native_vector
    (A : ActualSpatialMetricAtlas X) (C : ActualSpatialMetricAtlas Q)
    (U : Set X) (Uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q)
    (chart : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (gram : ∀p : U,A.metric p.val=C.metric (e p))
    (smooth : ∀a b,ContDiffOn ℝ ∞ (A.transition a b) (A.spinOverlap a b))
    (E Z : RestActualSpatialDivergenceField C) (p : U)
    (D : ActualSpinEndHeightCover X I) (i : I) (tail : D.tail i⊆(A.chart p.val).source)
    (rad : ∀ᶠ x in D.markedEndFilter i,‖A.chart p.val x‖=Real.exp (D.height x))
    (Λ : X→ℝ) (L : SpaceModel→ℝ)
    (germ : ∀ᶠ x in D.markedEndFilter i,
      (Λ ∘ (A.chart p.val).symm)=ᶠ[𝓝 (A.chart p.val x)] L)
    (Rc k C₀ K : ℝ) :
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z
    let c := A.chart p.val
    let g := C.metric (e p)
    let h := A.metric p.val
    let f := Filter.comap (fun y : SpaceModel=>‖y‖) atTop
    let l := Λ ∘ c.symm
    Tendsto (fun y a b=>nativeSpinConformalMetric g L y a b) f (𝓝 actualSpinIdentitySlots) →
    (∀ᶠ y in f,(L y)^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric g L) y
      ≤C₀*Real.exp (-k*Real.log ‖y‖)) →
    (∀y : SpaceModel,Rc≤‖y‖→y∈(C.chart (e p)).target ∧
      |actualNativeElectricCoefficient g (actualPhysicalTransportNativeEPlus E Z (e p)) y y/2-1|
        ≤K*((1+Real.log ‖y‖)/‖y‖)) →
    Tendsto (fun y=>L y • actualPhysicalTransportNativeEPlus E Z (e p) y-actualNativeFrameD g L y) f (𝓝 0) →
    Tendsto (fun x a b=>nativeSpinConformalMetric h l (c x) a b) (D.markedEndFilter i) (𝓝 actualSpinIdentitySlots) ∧
    (∀ᶠ x in D.markedEndFilter i,(Λ x)^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric h l) (c x)
      ≤C₀*Real.exp (-k*D.height x)) ∧
    (∀y : SpaceModel,Rc≤‖y‖→
      |actualNativeElectricCoefficient h
        (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl X) U Uo E' Z' p.val) y y/2-1|
        ≤K*((1+Real.log ‖y‖)/‖y‖)) ∧
    Tendsto (fun x=>Λ x • actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl X) U Uo E' Z' p.val (c x)-
      actualNativeFrameD h l (c x)) (D.markedEndFilter i) (𝓝 0) := by
  classical
  intro E' Z' c g h f l limit jet price vector
  have yfar : Tendsto (fun x=>‖c x‖) (D.markedEndFilter i) atTop := by
    apply tendsto_atTop.mpr
    intro a
    have deep : ∀ᶠ x in D.markedEndFilter i,x∈D.tail i ∧ max 2 a≤D.depth i x :=
      (D.eventually_on_same_marked_end i _).2 ⟨max 2 a,fun _ hx d=>⟨hx,d⟩⟩
    filter_upwards [deep,rad] with x hx r
    have aD : a≤D.depth i x := (le_max_right _ _).trans hx.2
    have d₂ : 2≤D.depth i x := (le_max_left _ _).trans hx.2
    change ‖c x‖=Real.exp (D.height x) at r
    rw [r,D.height_on_end i hx.1,actual_spin_depth_profile_far _ d₂]
    linarith only [aD,Real.add_one_le_exp (D.depth i x)]
  have write : Tendsto c (D.markedEndFilter i) f := tendsto_comap_iff.mpr yfar
  have src : ∀ᶠ x in D.markedEndFilter i,x∈c.source :=
    ((D.eventually_on_same_marked_end i _).2 ⟨0,fun _ h _=>h⟩).mono (fun _ h=>tail h)
  have hg : h=g := gram p
  have ext : ∀ᶠ x in D.markedEndFilter i,
      (fun z a b=>nativeSpinConformalMetric h l z a b)=ᶠ[𝓝 (c x)]
        (fun z a b=>nativeSpinConformalMetric g L z a b) := by
    filter_upwards [germ] with x hx
    filter_upwards [hx] with z hz
    change (fun a b=>((l z)^2 • h z) a b)=(fun a b=>((L z)^2 • g z) a b)
    change l z=L z at hz
    rw [hg,hz]
  have sameVal : ∀ᶠ x in D.markedEndFilter i,Λ x=L (c x) := by
    filter_upwards [src,germ] with x xs eq
    have v := eq.eq_of_nhds
    change Λ (c.symm (c x))=L (c x) at v
    rwa [c.left_inv xs] at v
  have reads : ∀y∈c.target,
      actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl X) U Uo E' Z' p.val y =
        actualPhysicalTransportNativeEPlus E Z (e p) y :=
    the_actual_unrotated_native_EPlus_on_the_true_positive_half_is_the_single_original_Maxwell_vector_in_its_literal_chart A C U Uo e chart gram smooth E Z p
  have target : c.target=(C.chart (e p)).target := by
    change (A.chart p.val).target=_
    rw [chart p]
    exact actual_spin_the_original_positive_chart_keeps_its_whole_written_target U Uo e C p
  refine ⟨(limit.comp write).congr' (ext.mono (fun _ z=>z.eq_of_nhds.symm)),?_,?_,?_⟩
  · filter_upwards [write.eventually jet,rad,sameVal,ext] with x J r a rg
    change ‖c x‖=Real.exp (D.height x) at r
    have logr : Real.log ‖c x‖=D.height x := by rw [r,Real.log_exp]
    have je : actualNativeMetricAxisJetCost (nativeSpinConformalMetric h l) (c x)=
        actualNativeMetricAxisJetCost (nativeSpinConformalMetric g L) (c x) := by
      unfold actualNativeMetricAxisJetCost
      rw [rg.fderiv_eq]
    rw [a,je,←logr]
    exact J
  · intro y hy
    have ⟨yt,value⟩ := price y hy
    have my : y∈c.target := target.symm ▸ yt
    unfold actualNativeElectricCoefficient
    rw [hg,reads y my]
    exact value
  · apply (vector.comp write).congr'
    filter_upwards [src,germ,sameVal] with x xs lG a
    have xT : c x∈c.target := c.map_source xs
    have fEq : fderiv ℝ l (c x)=fderiv ℝ L (c x) := lG.fderiv_eq
    have nEq : actualNativeFrameD h l (c x)=actualNativeFrameD g L (c x) := by
      unfold actualNativeFrameD normCutSpatialPartial
      rw [hg,fEq]
    change L (c x) • actualPhysicalTransportNativeEPlus E Z (e p) (c x)-actualNativeFrameD g L (c x)=_
    rw [a,reads _ xT,nEq]

#print axioms the_actual_unrotated_native_EPlus_on_the_true_positive_half_is_the_single_original_Maxwell_vector_in_its_literal_chart
#print axioms the_true_original_harmonic_book_and_same_positive_amplitude_supply_the_literal_doubled_ADM_metric_jet_radial_price_and_vanishing_native_vector
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
