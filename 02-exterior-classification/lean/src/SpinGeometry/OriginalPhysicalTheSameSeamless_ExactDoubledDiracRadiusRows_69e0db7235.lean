import C30RSeatSpin.OriginalPhysicalTheActualSeamlessPagesKeepTheOriginalCutAndEveryLiteralLogCoordinateR4
import integration_tod3.SpinActualTheActualPositiveHalfRetainsItsOriginalGaussBookInEveryLiteralNativeChart

/-! Both radial requirements of the growing Dirac seed use the old
harmonic ADM mark on the same positive page of the actual seamless
double. The source, cut depth and radius are consequences of the original
log collar and of the literally transported original chart. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology MeasureTheory Tod4 SpinEnd SpinClifford RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

universe u v w
variable {Q : Type u} {I : Type v} {Z : Type w}
  [TopologicalSpace Q] [Nonempty Q] [SecondCountableTopology Q]
  [MeasurableSpace Q] [BorelSpace Q] [Fintype I] [TopologicalSpace Z]
local notation "b" => (actualSeamlessOriginalBoundaryHeight : Q→ℝ)
local notation "B" => ActualSpinCompactHeightDouble b
local notation "U" => actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
local notation "Uo" => actual_spin_the_true_signed_height_makes_the_genuine_positive_sheet_open b

theorem the_same_actual_seamless_Dirac_height_keeps_both_literal_ADM_radius_rows_in_the_original_positive_harmonic_chart
    [ChartedSpace SpaceModel B] (A : ActualSpatialMetricAtlas B) (P : ActualSpatialMetricAtlas Q)
    (D : ActualSpinEndHeightCover B (Bool×I)) (i : I)
    (C : ActualTopologicalProductCollar Q Z) (a R : ℝ) (a₀ : 0≤a) :
    let e : U≃ₜ Q := actualSeamlessOriginalPositiveProjection
    letI : Nonempty U := ⟨e.symm Classical.ofNonempty⟩
    let G := actualSeamlessLiteralSignedLogCollar C false
    let L := max R (Real.exp (a+3))
    ∀ p : U,
    (∀q : U,A.chart q.val=actualSpinOriginalChartInThePositiveHalf U Uo e P q) →
    D.tail (false,i)=(actualSpinTrueOpenTailAbovePhysicalHeight G a : Set B) →
    D.depth (false,i)=actualSpinNativeSmoothCutHeightProfile a ∘ actualSpinRawOriginalCollarClock G →
    (∀q∈C.U,q∈(P.chart (e p)).source ∧ actualSpinRawOriginalCollarClock C q=Real.log ‖P.chart (e p) q‖) →
    (∀y : SpaceModel,R≤‖y‖→y∈(P.chart (e p)).target ∧ (P.chart (e p)).symm y∈C.U) →
    D.tail (false,i)⊆U ∧ D.tail (false,i)⊆(A.chart p.val).source ∧
    (∀ᶠx in D.markedEndFilter (false,i),‖A.chart p.val x‖=Real.exp (D.height x)) ∧
    ∀y : SpaceModel,L≤‖y‖→y∈(A.chart p.val).target ∧ (A.chart p.val).symm y∈D.tail (false,i) ∧
      D.depth (false,i) ((A.chart p.val).symm y)=Real.log ‖y‖ := by
  classical
  intro e G L p chart tail depth read back
  letI : Nonempty U := ⟨e.symm Classical.ofNonempty⟩
  let ofU := ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
  let Pplus := A.restrictOpen U Uo
  obtain ⟨positive,owned,raw⟩ :=
    the_actual_positive_seamless_page_reads_exactly_the_original_radius_in_the_same_orbit_and_does_not_create_a_new_end C
  obtain ⟨fw,_inv,_tar,source⟩ :=
    actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e P chart
  have target : (A.chart p.val).target=(P.chart (e p)).target := by
    rw [chart p]
    exact actual_spin_the_original_positive_chart_keeps_its_whole_written_target U Uo e P p
  have readNative (x : B) (hx : x∈G.U) :
      x∈(A.chart p.val).source ∧ (G.coordinates ⟨x,hx⟩).2.val=Real.log ‖A.chart p.val x‖ := by
    let v : U := ⟨x,positive x hx⟩
    have inC : e v∈C.U := (owned v).mp hx
    have q := read (e v) inC
    have pSource : v∈(Pplus.chart p).source := by rw [source p];exact q.1
    have vSource : x∈(A.chart p.val).source := pSource.2
    have wr : A.chart p.val x=P.chart (e p) (e v) := fw p v
    refine ⟨vSource,?_⟩
    rw [←actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate G _ hx,raw v hx,wr]
    exact q.2
  have backNative (y : SpaceModel) (hy : R≤‖y‖) :
      y∈(A.chart p.val).target ∧ (A.chart p.val).symm y∈G.U := by
    obtain ⟨yt,q⟩ := back y hy
    have w : (A.chart p.val).symm y=(e.symm ((P.chart (e p)).symm y)).val := by
      rw [chart p]
      change ofU (e.symm ((P.chart (e p)).symm y))=_
      exact ActualSpatialMetricAtlas.restrictOpenInclusion_apply U Uo _
    refine ⟨target.symm ▸ yt,?_⟩
    rw [w]
    apply (owned _).mpr
    exact (e.apply_symm_apply _).symm ▸ q
  have half : D.tail (false,i)⊆U := by
    intro x hx
    obtain ⟨h,_⟩ :=
      (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate G a x).mp (tail ▸ hx)
    exact positive x h
  exact ⟨half,actual_spin_the_same_ADM_chart_and_its_own_log_end_pay_both_exact_growing_radius_rows
    D A (false,i) p.val G a R a₀ tail depth readNative backNative⟩

#print axioms the_same_actual_seamless_Dirac_height_keeps_both_literal_ADM_radius_rows_in_the_original_positive_harmonic_chart
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
