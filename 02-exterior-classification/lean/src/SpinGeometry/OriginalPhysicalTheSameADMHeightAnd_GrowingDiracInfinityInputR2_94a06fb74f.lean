import C30RSeatSpin.OriginalPhysicalTheSameSignedHarmonicEndProducesTheGlobalPositiveCalibratedDiracAmplitudeR3
import C30RSeatSpin.OriginalPhysicalTheSamePositiveHarmonicChartTransfersItsExactGrowingDiracMetricJetAndNativeMaxwellRemainderR2
import C30RSeatSpin.OriginalPhysicalTheActualPositiveDiracRimUsesItsOwnOriginalSwitchedFluxAndOneVanishingNativeRemainderR2

/-! The actual ADM end data for the growing physical Dirac sequence. The
normalized Ernst height gives the globally positive amplitude. Its
original harmonic mark, original Gauss currents and measured
logarithmic norm are sufficient for all of the outgoing rim inputs,
whether the same physical double does or does not have a finite face. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford RestHarmonic SpinRegularization
open SwitchedFlux PairedGeometry
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S X Q I : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [TopologicalSpace X] [ChartedSpace SpaceModel X] [TopologicalSpace Q] [Fintype I]

set_option maxHeartbeats 15000000 in
theorem the_one_original_physical_ADM_book_produces_its_actual_global_positive_amplitude_and_all_matched_growing_Dirac_rim_inputs
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (O : RestActualOriginalPhysicalEndReceipt H τ)
    (mp : 0<O.sameADMMass) (A : ActualSpatialMetricAtlas X) (C : ActualSpatialMetricAtlas Q)
    (F : ActualC30RMarkedSpinLift A)
    (U : Set X) (Uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q)
    (chart : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U Uo e C p)
    (gram : ∀p : U,A.metric p.val=C.metric (e p))
    (smooth : ∀a b,ContDiffOn ℝ ∞ (A.transition a b) (A.spinOverlap a b))
    (E Z : RestActualSpatialDivergenceField C) (p : U)
    (D : ActualSpinEndHeightCover X I) (i : I)
    (tail : D.tail i⊆(A.chart p.val).source) (inside : D.tail i⊆U)
    (forward : ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p.val) (A.chart p.val).source)
    (backward : ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p.val).symm (A.chart p.val).target)
    (σ : ℝ) (hand : σ=1 ∨ σ= -1)
    (sy : ∀y∈(A.chart p.val).target,∀a b,A.metric p.val y a b=A.metric p.val y b a)
    (pos : ∀y∈(A.chart p.val).target,∀v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p.val y) v)
    (marked : ∀y∈(A.chart p.val).target,
      F.coframe p.val y=actualPhysicalOrientedSpinCoframe σ (A.metric p.val y))
    (written : restActualSpatialWrittenSmooth A D.height)
    (grad : ∃T B : ℝ,∀x∈U∩D.tail i,T≤D.height x→F.physicalScalarGradientLength D.height x≤B)
    (W : SpaceModel≃L[ℝ]SpaceModel) (normW : ∀y,‖W y‖=‖y‖)
    (rad : ∀ᶠ x in D.markedEndFilter i,‖A.chart p.val x‖=Real.exp (D.height x))
    (R k C₀ K : ℝ) (outer : ∀y : SpaceModel,R≤‖y‖→y∈(A.chart p.val).target ∧
      (A.chart p.val).symm y∈D.tail i ∧ D.depth i ((A.chart p.val).symm y)=Real.log ‖y‖) :
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z
    let c := A.chart p.val
    let h := A.metric p.val
    let g := C.metric (e p)
    let f := Filter.comap (fun y : SpaceModel=>‖y‖) atTop
    let L := trueOuterErnstLapse H τ O ∘ W
    let E₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo E' (fun _=>0)
    let Z₀ := actualSpinOriginalDiagonalVectorWithOneSidedFace U Uo Z' (fun _=>0)
    (∃C : ℝ,0≤C ∧ ∀ᶠ x in D.markedEndFilter i,∀hx:x∈U,
      |E'.pairing (D.height ∘ Subtype.val) ⟨x,hx⟩|≤C ∧
      |Z'.pairing (D.height ∘ Subtype.val) ⟨x,hx⟩|≤C) →
    Tendsto (fun y a b=>nativeSpinConformalMetric g L y a b) f (𝓝 actualSpinIdentitySlots) →
    (∀ᶠ y in f,(L y)^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric g L) y
      ≤C₀*Real.exp (-k*Real.log ‖y‖)) →
    (∀y : SpaceModel,R≤‖y‖→y∈(C.chart (e p)).target ∧
      |actualNativeElectricCoefficient g (actualPhysicalTransportNativeEPlus E Z (e p)) y y/2-1|
        ≤K*((1+Real.log ‖y‖)/‖y‖)) →
    Tendsto (fun y=>L y • actualPhysicalTransportNativeEPlus E Z (e p) y-actualNativeFrameD g L y) f (𝓝 0) →
    ∃ (Λ : X→ℝ) (Hᵣ Bᵣ : ℝ),
      let l := Λ ∘ c.symm
      let d := fun x=>actualNativeFrameD h (D.height ∘ c.symm) (c x)
      let a := fun x=>dot (d x) (actualNativeFrameD h l (c x))
      ContMDiff CutModel RModel ∞ Λ ∧ (∀x,0<Λ x) ∧ ContDiffOn ℝ ∞ l c.target ∧
      (∀ᶠ x in D.markedEndFilter i,l=ᶠ[𝓝 (c x)] L) ∧ Tendsto Λ (D.markedEndFilter i) atTop ∧
      (∀y : ℝ→SpaceModel,(∀ᶠ r in atTop,‖y r‖=r)→
        Tendsto (fun r=>Λ (c.symm (y r))/r) atTop (𝓝 O.sameADMMass⁻¹)) ∧
      Tendsto (fun x a b=>nativeSpinConformalMetric h l (c x) a b) (D.markedEndFilter i) (𝓝 actualSpinIdentitySlots) ∧
      (∀ᶠx in D.markedEndFilter i,(Λ x)^2*actualNativeMetricAxisJetCost (nativeSpinConformalMetric h l) (c x)
        ≤C₀*Real.exp (-k*D.height x)) ∧
      (∀y : SpaceModel,R≤‖y‖→
        |actualNativeElectricCoefficient h
          (actualOriginalNativeTransportEPlusOnTheChosenHalf A (Homeomorph.refl X) U Uo E' Z' p.val) y y/2-1|
          ≤K*((1+Real.log ‖y‖)/‖y‖)) ∧
      0≤Bᵣ ∧ (∀ᶠ x in D.markedEndFilter i,|a x/Λ x|≤Hᵣ ∧ dot (d x) (d x)≤Bᵣ^2) ∧
      Tendsto (fun x=>Λ x*(actualDoubleSwitchedPairing (A:=A) E₀ D.height x-
        actualDoubleSwitchedPairing (A:=A) Z₀ D.height x/2)-a x) (D.markedEndFilter i) (𝓝 0) := by
  classical
  intro E' Z' c h g f L E₀ Z₀ bounds near jet price error
  obtain ⟨Λ,reg,positive,seed,germ,calibrate⟩ :=
    the_actual_marked_dirac_end_and_its_original_signed_harmonic_chart_supply_a_global_positive_amplitude_and_all_its_physical_mass_calibrations
      H τ O mp D A i p.val tail forward backward W normW rad R outer
  obtain ⟨metric,fast,radial,small⟩ :=
    the_true_original_harmonic_book_and_same_positive_amplitude_supply_the_literal_doubled_ADM_metric_jet_radial_price_and_vanishing_native_vector
      A C U Uo e chart gram smooth E Z p D i tail rad Λ L germ R k C₀ K near jet price error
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
  have wfar : Tendsto (fun x=>‖W (c x)‖) (D.markedEndFilter i) atTop := by
    simpa only [normW] using yfar
  have rat := original_measured_lapse_calibration H τ O mp (fun x=>W (c x)) wfar
  have inSource : ∀ᶠ x in D.markedEndFilter i,x∈c.source :=
    ((D.eventually_on_same_marked_end i _).2 ⟨0,fun _ h _=>h⟩).mono (fun _ h=>tail h)
  have value : ∀ᶠ x in D.markedEndFilter i,Λ x=L (c x) := by
    filter_upwards [inSource,germ] with x sx eq
    have w := eq.eq_of_nhds
    change Λ (c.symm (c x))=L (c x) at w
    rwa [c.left_inv sx] at w
  have ratio : Tendsto (fun x=>Λ x/‖c x‖) (D.markedEndFilter i) (𝓝 O.sameADMMass⁻¹) := by
    apply rat.congr'
    filter_upwards [value] with x w
    change L (c x)/‖W (c x)‖=Λ x/‖c x‖
    rw [w,normW]
  have lower : 0<O.sameADMMass⁻¹/2 := half_pos (inv_pos.mpr mp)
  have slow : O.sameADMMass⁻¹/2<O.sameADMMass⁻¹ := half_lt_self (inv_pos.mpr mp)
  have diverge : Tendsto Λ (D.markedEndFilter i) atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [ratio.eventually_const_le slow,yfar.eventually_ge_atTop (max 1 (a/(O.sameADMMass⁻¹/2)))] with x rx xx
    have y0 : 0<‖c x‖ := zero_lt_one.trans_le ((le_max_left _ _).trans xx)
    have aval : a/(O.sameADMMass⁻¹/2)≤‖c x‖ := (le_max_right _ _).trans xx
    calc
      a≤‖c x‖*(O.sameADMMass⁻¹/2) := (div_le_iff₀ lower).mp aval
      _≤Λ x := by rw [mul_comm]; exact (le_div_iff₀ y0).mp rx
  obtain ⟨Hr,Br,br,shell,rim⟩ :=
    the_same_measured_ADM_rim_and_its_actual_vanishing_native_vector_supply_both_true_growing_Dirac_flux_hypotheses
      A F U Uo smooth E' Z' D i p tail inside written σ hand sy pos marked grad bounds Λ
        (diverge.eventually_ge_atTop 1) small
  exact ⟨Λ,Hr,Br,reg,positive,seed,germ,diverge,calibrate,metric,fast,radial,br,shell,rim⟩

#print axioms the_one_original_physical_ADM_book_produces_its_actual_global_positive_amplitude_and_all_matched_growing_Dirac_rim_inputs
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
