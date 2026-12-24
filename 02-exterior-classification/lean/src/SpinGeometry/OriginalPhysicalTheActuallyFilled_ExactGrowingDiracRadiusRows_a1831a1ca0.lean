import C30RSeatSpin.OriginalPhysicalTheSameSeamlessPositiveADMEndSuppliesBothExactDoubledDiracRadiusRows
import C30RSeatSpin.OriginalPhysicalTheSameRegularRimsDirectlyConstructTheirOwnFilledHalfAndPreserveTheCompleteUnboundedCompactCore

/-! Filling the true finite faces does not disturb either ADM radius
condition of the original unbounded harmonic far end. Keep the actual
positive page and its original writing, even when a nonempty physical
seam has been attached elsewhere. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology MeasureTheory Tod4 SpinEnd SpinClifford RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

universe u v w x
variable {Q : Type u} {I : Type v} {Z : Type w} {X:Type x}
  [TopologicalSpace Q] [Nonempty Q] [SecondCountableTopology Q] [TopologicalSpace X]
  [MeasurableSpace Q] [BorelSpace Q] [Fintype I] [TopologicalSpace Z]
  {b:X→ℝ}
local notation "B" => ActualSpinCompactHeightDouble b
local notation "U" => actualSpinGenuineOriginalOpenHalfOfConstructedDouble b
local notation "Uo" => actual_spin_the_true_signed_height_makes_the_genuine_positive_sheet_open b

theorem the_actual_physically_filled_double_keeps_its_original_positive_harmonic_chart_and_both_exact_growing_Dirac_radius_rows
    (bc:Continuous b) (bn:∀x,0≤b x) (e₀:(b ⁻¹' Ioi (0:ℝ):Set X)≃ₜQ)
    [ChartedSpace SpaceModel B] (A : ActualSpatialMetricAtlas B) (P : ActualSpatialMetricAtlas Q)
    (D : ActualSpinEndHeightCover B (Bool×I)) (i : I)
    (C : ActualTopologicalProductCollar Q Z) (a R ε : ℝ) (a₀ : 0≤a) (ep:0<ε)
    (away:∀q∈(C.U:Set Q),ε≤b (e₀.symm q).val) :
    let e : U≃ₜ Q := (actualSpinTrueOpenHalfIdentifiesExactlyTheOriginalOpenSection b bc bn).trans e₀
    letI : Nonempty U := ⟨e.symm Classical.ofNonempty⟩
    let Cx := actualSpinOldOrbitCollarOnTheSameFilledOpenHalf bc e₀ C ε ep away
    let far (x:X) (hx:x∈Cx.U) : 0<b x :=
      (((actual_spin_the_filled_half_keeps_the_actual_quotient_chart_both_depth_and_angle
        bc e₀ C ε ep away).1 x).mp hx).choose
    let G := actualSpinTheOriginalUnboundedEndOnItsSignedGraph bc bn Cx far false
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
  intro e Cx far G L p chart tail depth read back
  letI : Nonempty U := ⟨e.symm Classical.ofNonempty⟩
  let ofU := ActualSpatialMetricAtlas.restrictOpenInclusion U Uo
  let Pplus := A.restrictOpen U Uo
  have xRead := actual_spin_the_filled_half_keeps_the_actual_quotient_chart_both_depth_and_angle
    bc e₀ C ε ep away
  let proj := actualSpinProjectCompactHeightDouble b
  have positive (x:B) (h:x∈G.U) : x∈U :=
    (show x∈U ∧ proj x∈Cx.U from h).1
  have original (q:U) (h:0<b (proj q.val)) : e q=e₀ ⟨proj q.val,h⟩ := rfl
  have owned (q:U) : q.val∈G.U↔e q∈C.U := by
    constructor
    · intro h
      have r : proj q.val∈Cx.U := (show q.val∈U ∧ proj q.val∈Cx.U from h).2
      obtain ⟨hp,hm⟩:=((xRead.1 (proj q.val)).mp r)
      rw [original q hp]
      exact hm
    · intro h
      let px := (actualSpinTrueOpenHalfIdentifiesExactlyTheOriginalOpenSection b bc bn) q
      have hp:0<b (proj q.val):=px.property
      rw [original q hp] at h
      exact (show q.val∈U ∧ proj q.val∈Cx.U from ⟨q.property,(xRead.1 _).mpr ⟨hp,h⟩⟩)
  have raw (q:U) (h:q.val∈G.U) :
      actualSpinRawOriginalCollarClock G q.val=actualSpinRawOriginalCollarClock C (e q) := by
    have r : proj q.val∈Cx.U := (show q.val∈U ∧ proj q.val∈Cx.U from h).2
    have bp := far (proj q.val) r
    have inC : e₀ ⟨proj q.val,bp⟩∈C.U := original q bp ▸ (owned q).mp h
    have c := xRead.2 (proj q.val) r bp inC
    rw [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate G _ h,
      actual_spin_the_two_lifted_physical_end_charts_read_the_same_original_radius_and_angle,
      original q bp,
      actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate C _ inC]
    exact congrArg (fun z=>z.2.val) c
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

#print axioms the_actual_physically_filled_double_keeps_its_original_positive_harmonic_chart_and_both_exact_growing_Dirac_radius_rows
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
