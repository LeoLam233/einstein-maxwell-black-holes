import TOD2_C30R_ACTUAL_THE_REAL_PRODUCT_ITSELF_PAYS_CONNECTED_COMPACT_ESCAPE_AND_ONE_DEEP_MATCHED_SEQUENCE_FIXES_ITS_LABEL_M475
import C30RSeatSpin.OriginalPhysicalTheSameNormalizedCutoffCollarAndItsOldSphericalMaterialWriterHaveExactlyTheSameTrueEndFilterR2

/-! A true normalized end and its true raw spherical writer need not
have equal log depths. A one-time cofinal registration already enters
the normalized chart. Every further *fixed* normalized clipped band
is compact, and the same raw product's genuinely closed deep layers
escape it. Thus both physical lapse traces transfer to the same actual
raw labeled product used in branch recovery. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 RestHarmonic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_same_original_raw_log_room_enters_every_fixed_true_normalized_physical_depth_once_the_labeled_sources_are_registered
    {Q X Y:Type*} [TopologicalSpace Q] [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (raw : OpenPartialHomeomorph Q (ℝ×X)) (norm : OpenPartialHomeomorph Q (ℝ×Y))
    (lo cut a b : ℝ) (lc:lo<cut) (ab:a<b)
    (rt:raw.target=Ioi lo ×ˢ (univ:Set X)) (nt:norm.target=Ioi a ×ˢ (univ:Set Y))
    (rclosed:IsClosed {q:Q|q∈raw.source ∧ cut≤(raw q).1})
    (reg:∃d:ℝ,∀q∈raw.source,d<(raw q).1→q∈norm.source ∧ b<(norm q).1) :
    ∀T:ℝ,∃d:ℝ,∀q∈raw.source,d<(raw q).1→q∈norm.source ∧ T<(norm q).1 := by
  intro T
  let B := max b T
  let K := Icc b B ×ˢ (univ:Set Y)
  have KT : K⊆norm.target := by
    rw [nt]
    intro z hz
    exact ⟨ab.trans_le hz.1.1,hz.2⟩
  have kc : IsCompact (norm.symm '' K) :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (norm.continuousOn_symm.mono KT)
  obtain ⟨d,rawreg⟩ := reg
  obtain ⟨s,_,escape⟩ :=
    (kn_actual_the_true_original_open_product_its_single_closed_deep_tail_and_connected_angles_produce_all_later_connected_escapes
      raw lo cut lc rt rclosed).2 (norm.symm '' K) kc
  refine ⟨max d s,?_⟩
  intro q hq h
  obtain ⟨qn,qb⟩ := rawreg q hq ((le_max_left d s).trans_lt h)
  refine ⟨qn,?_⟩
  by_contra! near
  have mk : norm q∈K := ⟨⟨qb.le,near.trans (le_max_right b T)⟩,mem_univ _⟩
  have escaped : q∈raw.symm '' (Ioi s×ˢ(univ:Set X)) :=
    ⟨raw q,⟨(le_max_right d s).trans_lt h,mem_univ _⟩,raw.left_inv hq⟩
  exact (Set.disjoint_left.mp escape) escaped ⟨norm q,mk,norm.left_inv qn⟩

theorem the_same_actual_raw_spherical_end_carries_every_vanishing_trace_of_its_own_normalized_physical_end
    {Q X Y:Type*} [TopologicalSpace Q] [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    (raw : OpenPartialHomeomorph Q (ℝ×X)) (norm : OpenPartialHomeomorph Q (ℝ×Y))
    (lo cut a b : ℝ) (lc:lo<cut) (ab:a<b)
    (rt:raw.target=Ioi lo ×ˢ (univ:Set X)) (nt:norm.target=Ioi a ×ˢ (univ:Set Y))
    (rclosed:IsClosed {q:Q|q∈raw.source ∧ cut≤(raw q).1})
    (reg:∃d:ℝ,∀q∈raw.source,d<(raw q).1→q∈norm.source ∧ b<(norm q).1)
    (N:Q→ℝ) (trace:∀ε:ℝ,0<ε→∃c:ℝ,∀q∈norm.source,c<(norm q).1→N q<ε) :
    ∀ε:ℝ,0<ε→∃d:ℝ,∀q∈raw.source,d<(raw q).1→N q<ε := by
  intro ε ep
  obtain ⟨T,price⟩ := trace ε ep
  obtain ⟨d,read⟩ :=
    the_same_original_raw_log_room_enters_every_fixed_true_normalized_physical_depth_once_the_labeled_sources_are_registered
      raw norm lo cut a b lc ab rt nt rclosed reg T
  exact ⟨d,fun q hq h=>price q (read q hq h).1 (read q hq h).2⟩

#print axioms the_same_original_raw_log_room_enters_every_fixed_true_normalized_physical_depth_once_the_labeled_sources_are_registered
#print axioms the_same_actual_raw_spherical_end_carries_every_vanishing_trace_of_its_own_normalized_physical_end
end
end EMClassification.Tod3.Recovery
