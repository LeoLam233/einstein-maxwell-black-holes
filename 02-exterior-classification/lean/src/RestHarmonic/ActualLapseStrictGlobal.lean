import integration_tod3.RestActualLapseAtlasStrongMaximum

/-! A finite collection of actual end neighborhoods with compact
complements makes each superlevel above the outer trace compact.
The same lapse is strictly less than one if one actual inner
sequence has trace zero. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_lapse_superlevels_compact_from_finitely_many_ends
    {Y I : Type*} [TopologicalSpace Y] [Fintype I]
    (N : Y→ℝ) (NC : Continuous N) (endTail : I→ℕ→Set Y)
    (core : ∀ k,IsCompact (⋃ i,endTail i k)ᶜ)
    (read : ∀ i c,1<c→∀ᶠ k in atTop,∀ y∈endTail i k,N y<c) :
    ∀ c,1<c→IsCompact {y | c≤N y} := by
  classical
  intro c hc
  have E (s : Finset I) :
      ∀ᶠ k in atTop,∀ i∈s,∀ y∈endTail i k,N y<c := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      filter_upwards [read i c hc,ih] with k A B j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact A
      · exact B j hj
  obtain ⟨k,K⟩ := (E Finset.univ).exists
  apply (core k).of_isClosed_subset (isClosed_le continuous_const NC)
  intro y hy
  change y∉⋃ i,endTail i k
  intro H
  obtain ⟨i,hi⟩ := mem_iUnion.mp H
  exact not_lt_of_ge hy (K i (Finset.mem_univ i) y hi)

theorem rest_mass_actual_written_lapse_continuous
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y) (N : Y→ℝ)
    (Ns : restActualSpatialWrittenSmooth A N) : Continuous N := by
  rw [continuous_iff_continuousAt]
  intro p
  let e := A.chart p
  have hp := A.memSource p
  have xT := e.map_source hp
  have D := (((Ns p) (e p) xT).contDiffAt (e.open_target.mem_nhds xT)).continuousAt
  have F := D.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds hp))
  apply F.congr
  filter_upwards [e.open_source.mem_nhds hp] with y hy
  change N (e.symm (e y))=N y
  rw [e.left_inv hy]

theorem rest_mass_actual_original_positive_lapse_strictly_below_one
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (A : ActualSpatialMetricAtlas Y) (N Q : Y→ℝ)
    (C : ∀ y,RestMassActualAtlasFoliationChart A N Q y)
    (hDim : Module.finrank ℝ SpaceTimeModel=4)
    (compact : ∀ c,1<c→IsCompact {y | c≤N y})
    (out inn : ℕ→Y)
    (Lout : Tendsto (fun n=>N (out n)) atTop (𝓝 1))
    (Lin : Tendsto (fun n=>N (inn n)) atTop (𝓝 0)) :
    ∀ y,0<N y ∧ N y<1 := by
  obtain ⟨Ns,positive,_,_⟩ :=
    rest_mass_actual_lapse_atlas_native_Jacobi_from_original_foliation_charts A N Q C hDim
  have NC := rest_mass_actual_written_lapse_continuous A N Ns
  have B (p : Y) : N p≤1 := by
    by_contra! H
    let c := (1+N p)/2
    have c0 : 1<c := by unfold c; linarith
    have cp : c≤N p := by unfold c; linarith
    obtain ⟨q,hq,M⟩ := (compact c c0).exists_isMaxOn (f:=N) ⟨p,cp⟩ NC.continuousOn
    have max (y : Y) : N y≤N q := by
      by_cases hy : c≤N y
      · exact M hy
      · exact (lt_of_not_ge hy).le.trans hq
    have same := rest_mass_actual_original_atlas_lapse_top_level_constant A N Q C hDim q max
    have O : Tendsto (fun _ : ℕ=>N q) atTop (𝓝 1) :=
      Lout.congr (fun n=>same (out n))
    have one : N q=1 := tendsto_nhds_unique tendsto_const_nhds O
    exact H.not_ge ((max p).trans_eq one)
  intro p
  refine ⟨positive p,lt_of_le_of_ne (B p) ?_⟩
  intro H
  have M (y : Y) : N y≤N p := (B y).trans_eq H.symm
  have Cn := rest_mass_actual_original_atlas_lapse_top_level_constant A N Q C hDim p M
  have I : Tendsto (fun _ : ℕ=>N p) atTop (𝓝 0) := Lin.congr (fun n=>Cn (inn n))
  exact one_ne_zero (H.symm.trans (tendsto_nhds_unique tendsto_const_nhds I))

#print axioms rest_mass_actual_lapse_superlevels_compact_from_finitely_many_ends
#print axioms rest_mass_actual_written_lapse_continuous
#print axioms rest_mass_actual_original_positive_lapse_strictly_below_one
end
end EMClassification.Tod3.RestHarmonic
