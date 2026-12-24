import C30RSeatSpin.OriginalPhysicalTheAllExtremeOriginalOpenSectionConstructsItsOwnSeamlessMeasuredSpinDoubleR5
import C30RSeatSpin.OriginalPhysicalTheSameHarmonicADMRayPaysBothOuterRadiusRowsOfTheActualNativeHeightBook

/-! With no true finite face, passage to the filled original page is
the identity on every old angular label, logarithmic depth and compact
cut. On the positive page of the actual double, each lifted collar keeps
precisely that same old chart and radius. This is the topological part
of the exhaustion and uses no assumptions about its measured prices. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology MeasureTheory Tod4 SpinEnd SpinClifford RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

universe u v w
variable {Q : Type u} [TopologicalSpace Q]
local notation "b" => (actualSeamlessOriginalBoundaryHeight : Q→ℝ)
local notation "B" => ActualSpinCompactHeightDouble b
local notation "U" => actualSpinGenuineOriginalOpenHalfOfConstructedDouble b

def actualSeamlessOriginalBaseProjection : (b ⁻¹' Ioi (0:ℝ) : Set Q) ≃ₜ Q := by
  have all : (b ⁻¹' Ioi (0:ℝ) : Set Q)=univ := eq_univ_of_forall fun q=>by
    change (0:ℝ)<actualSeamlessOriginalBoundaryHeight q
    exact zero_lt_one
  exact (Homeomorph.setCongr all).trans (Homeomorph.Set.univ Q)

private theorem actualSeamlessOneAway {Z : Type w} [TopologicalSpace Z]
    (C : ActualTopologicalProductCollar Q Z) :
    ∀q∈C.U,(1:ℝ)/2≤b (actualSeamlessOriginalBaseProjection.symm q).val := by
  intro _ _
  change (1:ℝ)/2≤1
  norm_num

def actualSeamlessBaseLogCollar {Z : Type w} [TopologicalSpace Z]
    (C : ActualTopologicalProductCollar Q Z) : ActualTopologicalProductCollar Q Z :=
  actualSpinOldOrbitCollarOnTheSameFilledOpenHalf continuous_const actualSeamlessOriginalBaseProjection
    C (1/2) (by norm_num) (actualSeamlessOneAway C)

def actualSeamlessLiteralSignedLogCollar {Z : Type w} [TopologicalSpace Z]
    (C : ActualTopologicalProductCollar Q Z) (s : Bool) : ActualTopologicalProductCollar B Z :=
  actualSpinTheOriginalUnboundedEndOnItsSignedGraph continuous_const (fun _=>zero_le_one)
    (actualSeamlessBaseLogCollar C) (fun _ _=>zero_lt_one) s

theorem the_unchanged_base_of_the_actual_seamless_double_reads_exactly_both_old_log_coordinates
    {Z : Type w} [TopologicalSpace Z] (C : ActualTopologicalProductCollar Q Z) :
    let L := actualSeamlessBaseLogCollar C
    (∀q,q∈L.U↔q∈C.U) ∧
    ∀q (h : q∈L.U) (h₀ : q∈C.U),L.coordinates ⟨q,h⟩=C.coordinates ⟨q,h₀⟩ := by
  intro L
  have bc : Continuous (actualSeamlessOriginalBoundaryHeight : Q→ℝ) := continuous_const
  have base := actual_spin_the_filled_half_keeps_the_actual_quotient_chart_both_depth_and_angle
    bc actualSeamlessOriginalBaseProjection C (1/2) (by norm_num) (actualSeamlessOneAway C)
  refine ⟨fun q=>?_,fun q hx hC=>?_⟩
  · have hq : 0<b q := zero_lt_one
    have E : ∀hp:0<b q,actualSeamlessOriginalBaseProjection ⟨q,hp⟩=q := fun _=>rfl
    have h : q∈L.U ↔ ∃hp:0<b q,actualSeamlessOriginalBaseProjection ⟨q,hp⟩∈C.U := base.1 q
    constructor
    · intro x
      obtain ⟨hp,original⟩ := h.mp x
      exact E hp ▸ original
    · intro original
      exact h.mpr ⟨hq,(E hq).symm ▸ original⟩
  · have hq : 0<b q := zero_lt_one
    have E : actualSeamlessOriginalBaseProjection ⟨q,hq⟩=q := rfl
    have mem : actualSeamlessOriginalBaseProjection ⟨q,hq⟩∈C.U := E.symm ▸ hC
    exact (base.2 q hx hq mem).trans (congrArg C.coordinates (Subtype.ext E))

theorem the_true_seamless_original_base_uses_the_identical_compact_cut_without_an_extra_core_input
    {I : Type v} [Fintype I] {Y : I→Type w} [∀i,TopologicalSpace (Y i)]
    (C : ∀i,ActualTopologicalProductCollar Q (Y i)) (d : I→ℝ) :
    originalDistinctAngularEndCut (fun i=>actualSeamlessBaseLogCollar (C i)) d (Finset.univ : Finset I)=
      originalDistinctAngularEndCut C d (Finset.univ : Finset I) := by
  ext q
  constructor
  · intro h i hi hz
    obtain ⟨r,z⟩ := the_unchanged_base_of_the_actual_seamless_double_reads_exactly_both_old_log_coordinates (C i)
    have hx := (r q).mpr hz
    have cmp := h i hi hx
    exact (congrArg (fun x : (Y i)×Ioi (C i).lower=>x.2.val) (z q hx hz)) ▸ cmp
  · intro h i hi hx
    obtain ⟨r,z⟩ := the_unchanged_base_of_the_actual_seamless_double_reads_exactly_both_old_log_coordinates (C i)
    have hz := (r q).mp hx
    have cmp := h i hi hz
    exact (congrArg (fun x : (Y i)×Ioi (C i).lower=>x.2.val) (z q hx hz)).symm ▸ cmp

theorem the_actual_positive_seamless_page_reads_exactly_the_original_radius_in_the_same_orbit_and_does_not_create_a_new_end
    [Nonempty Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
    {Z : Type w} [TopologicalSpace Z] (C : ActualTopologicalProductCollar Q Z) :
    let e : U≃ₜ Q := actualSeamlessOriginalPositiveProjection
    let A := actualSeamlessLiteralSignedLogCollar C false
    (∀x∈A.U,x∈U) ∧
      (∀p : U,p.val∈A.U↔e p∈C.U) ∧
      ∀p : U,p.val∈A.U→actualSpinRawOriginalCollarClock A p.val=actualSpinRawOriginalCollarClock C (e p) := by
  intro e A
  let S := actualSeamlessBaseLogCollar C
  let proj := actualSpinProjectCompactHeightDouble b
  obtain ⟨native,write⟩ := the_unchanged_base_of_the_actual_seamless_double_reads_exactly_both_old_log_coordinates C
  have E (p : U) : e p=proj p.val := rfl
  have owns (p : U) : p.val∈A.U↔e p∈C.U := by
    change (0<actualSpinSignedCompactHeightDouble b p.val ∧ proj p.val∈S.U) ↔ e p∈C.U
    rw [native (proj p.val),E p]
    exact ⟨And.right,fun q=>⟨p.property,q⟩⟩
  refine ⟨fun _ h=>h.1,owns,fun p hp=>?_⟩
  have hS : proj p.val∈S.U := hp.2
  have hC : proj p.val∈C.U := (native (proj p.val)).mp hS
  have h : e p∈C.U := (E p).symm ▸ hC
  rw [actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate A _ hp,
      actual_spin_original_collar_clock_reads_its_own_physical_radial_coordinate C _ h]
  change ((S.coordinates ⟨proj p.val,hS⟩).2.val)=((C.coordinates ⟨e p,h⟩).2.val)
  have eqr : (⟨proj p.val,hC⟩ : C.U)=⟨e p,h⟩ := by
    apply Subtype.ext
    change proj p.val=e p
    exact (E p).symm
  have eq := (write (proj p.val) hS hC).trans (congrArg C.coordinates eqr)
  exact congrArg (fun x=>x.2.val) eq

#print axioms the_true_seamless_original_base_uses_the_identical_compact_cut_without_an_extra_core_input
#print axioms the_actual_positive_seamless_page_reads_exactly_the_original_radius_in_the_same_orbit_and_does_not_create_a_new_end
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
