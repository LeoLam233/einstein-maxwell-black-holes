import TOD2_C30R_ACTUAL_THE_CLOSED_COMPACT_REMAINDER_OF_THE_GENUINE_OPEN_ENDS_PAYS_ALL_NAMED_TAILS_THE_POSITIVE_OLD_ADM_MASS_AND_THE_ONE_ORIGINAL_DYONIC_PHASE_M420
import C30RSeatSpin.OriginalPhysicalCompactAngularLapseWindowsCoverOneWholeActualCountedLogarithmicTail

/-! For each old named collar, the classification's existing one deep
overlap with the actual final log chart suffices. The old closed
deeper levels escape every compact set. Consequently no old named
point can stay in a finite slab of that same final chart, and the
whole-tail lapse limit pays precisely the original branch hypothesis.
The two depth functions are not identified or renormalized. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Topology Tod4 SpinClifford RestHarmonic
open EMClassification.Tod3.C30RSeatFlux
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {Q : Type*} [TopologicalSpace Q] {A : ActualSpatialMetricAtlas Q}

private theorem the_old_original_cut_height_is_continuous_on_its_actual_collar
    (P : RestMassActualEscapingCollar A) : ContinuousOn P.σ P.U := by
  intro q hq
  let e := A.chart q
  have qs : q∈e.source := A.memSource q
  have qt : e q∈e.target := e.map_source qs
  have p : e.symm (e q)∈P.U := (e.left_inv qs).symm ▸ hq
  have c : ContinuousAt ((P.σ ∘ e.symm) ∘ e) q :=
    (P.localSmooth q (e q) qt p).continuousAt.comp (e.continuousAt qs)
  have eq : ((P.σ ∘ e.symm) ∘ e)=ᶠ[𝓝 q] P.σ := by
    filter_upwards [e.open_source.mem_nhds qs] with x h
    change P.σ (e.symm (e x))=P.σ x
    rw [e.left_inv h]
  exact (c.congr eq).continuousWithinAt

theorem the_closed_deep_levels_of_the_same_old_named_collar_do_not_meet_any_fixed_original_compact_set
    (P : RestMassActualEscapingCollar A) (K : Set Q) (Kc : IsCompact K) :
    ∃ n,Disjoint (knActualTrueOpenPhysicalInnerTail P n) K := by
  let V : Set Q := {q | q∈P.U ∧ P.base≤P.σ q}
  have Vc : IsClosed V := P.closedTail P.base (by linarith)
  have comp : IsCompact (K∩V) := Kc.inter_right Vc
  have localC : ContinuousOn P.σ (K∩V) :=
    (the_old_original_cut_height_is_continuous_on_its_actual_collar P).mono (fun _ x=>x.2.1)
  obtain ⟨B,bound⟩ := (comp.image_of_continuousOn localC).bddAbove
  obtain ⟨n,late⟩ := exists_nat_gt (B-P.base)
  refine ⟨n,Set.disjoint_left.mpr ?_⟩
  intro q hq hK
  have depth : P.base+(n:ℝ)<P.σ q := hq.2
  have old : P.base≤P.σ q :=
    (le_add_of_nonneg_right (Nat.cast_nonneg n)).trans depth.le
  have up : P.σ q≤B := bound ⟨q,⟨hK,hq.1,old⟩,rfl⟩
  linarith only [up,depth,late]

theorem the_same_old_physical_inner_label_has_all_late_points_above_every_cut_of_its_already_matched_final_log_chart
    {C : Type*} [TopologicalSpace C] [CompactSpace C]
    (P : RestMassActualEscapingCollar A) (l : OpenPartialHomeomorph Q (ℝ×C)) (b a : ℝ) (ba : b<a)
    (target : l.target=Ioi b×ˢ(univ:Set C))
    (oneOverlap : ∃n : ℕ,∀q∈knActualTrueOpenPhysicalInnerTail P n,q∈l.source ∧ a≤(l q).1) :
    ∀d>b,∃n : ℕ,∀q∈knActualTrueOpenPhysicalInnerTail P n,q∈l.source ∧ d≤(l q).1 := by
  intro d _
  let K := l.symm '' (Icc a d×ˢ(univ:Set C))
  have inside : (Icc a d×ˢ(univ:Set C))⊆l.target := by
    rw [target]
    exact fun z hz=>⟨ba.trans_le hz.1.1,hz.2⟩
  have Kc : IsCompact K :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (l.continuousOn_symm.mono inside)
  obtain ⟨n₀,fit⟩ := oneOverlap
  obtain ⟨n₁,avoid⟩ := the_closed_deep_levels_of_the_same_old_named_collar_do_not_meet_any_fixed_original_compact_set P K Kc
  let n := max n₀ n₁
  refine ⟨n,fun q hq=>?_⟩
  have n₀n : (n₀:ℝ)≤n := Nat.cast_le.mpr (le_max_left _ _)
  have n₁n : (n₁:ℝ)≤n := Nat.cast_le.mpr (le_max_right _ _)
  have h₀ : q∈knActualTrueOpenPhysicalInnerTail P n₀ := ⟨hq.1,by linarith only [n₀n,hq.2]⟩
  have h₁ : q∈knActualTrueOpenPhysicalInnerTail P n₁ := ⟨hq.1,by linarith only [n₁n,hq.2]⟩
  obtain ⟨src,first⟩ := fit q h₀
  refine ⟨src,?_⟩
  by_contra! h
  have mem : q∈K := ⟨l q,⟨⟨first,h.le⟩,mem_univ _⟩,l.left_inv src⟩
  exact Set.disjoint_left.mp avoid h₁ mem

theorem the_true_uniform_final_lapse_on_the_already_matched_marked_log_chart_pays_the_literal_old_named_inner_branch_condition
    {C : Type*} [TopologicalSpace C] [CompactSpace C]
    (P : RestMassActualEscapingCollar A) (l : OpenPartialHomeomorph Q (ℝ×C)) (b a : ℝ) (ba : b<a)
    (target : l.target=Ioi b×ˢ(univ:Set C))
    (oneOverlap : ∃n : ℕ,∀q∈knActualTrueOpenPhysicalInnerTail P n,q∈l.source ∧ a≤(l q).1)
    (N : Q→ℝ) (small : ∀ε>0,∃d>b,∀q∈l.source,d≤(l q).1→|N q|<ε) :
    ∀ε>0,∃n : ℕ,∀q∈knActualTrueOpenPhysicalInnerTail P n,N q<ε := by
  intro ε ep
  obtain ⟨d,dp,price⟩ := small ε ep
  obtain ⟨n,above⟩ :=
    the_same_old_physical_inner_label_has_all_late_points_above_every_cut_of_its_already_matched_final_log_chart
      P l b a ba target oneOverlap d dp
  exact ⟨n,fun q h=>(le_abs_self _).trans_lt (price q (above q h).1 (above q h).2)⟩

#print axioms the_true_uniform_final_lapse_on_the_already_matched_marked_log_chart_pays_the_literal_old_named_inner_branch_condition
end
end EMClassification.Tod3.Recovery
