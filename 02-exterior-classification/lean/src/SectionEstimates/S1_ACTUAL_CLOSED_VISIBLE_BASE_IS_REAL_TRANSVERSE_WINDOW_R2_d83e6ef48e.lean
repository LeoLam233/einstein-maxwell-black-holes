import TOD4_S1_ACTUAL_OLD_CUT_PHYSICAL_CAUSAL_CROSSING_R3
import TOD4_TOD5_S1_ACTUAL_EXACT_FIRST_TEMPORAL_CLOCK_MAKES_THE_TRUE_TRANSVERSE_SLICE_AN_OPEN_CHART_OF_ITS_OWN_QUOTIENT

open Set Filter Function Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- At a genuine simple edge the collapsed vertical fibre is
approached inside the same selected positive-gap half. Thus the
visible closed projection is exactly the relative closure of
the genuine open visible fibres, not an arbitrary addition of
points on the transverse boundary. -/
theorem actualS1_genuine_open_positive_gap_has_exact_closed_visible_base_in_the_same_window
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Set E) (Oo : IsOpen O) (h : E→ℝ) (hC : ContinuousOn h O)
    (edge : ∀ x∈O,h x=0→DifferentiableAt ℝ h x ∧ fderiv ℝ h x≠0)
    (x : E) (X : x∈O) :
    x∈closure (O∩{y | 0<h y})↔0≤h x := by
  constructor
  · intro K
    by_contra N
    have H : h x<0 := lt_of_not_ge N
    have T : h ⁻¹' Iio (0:ℝ)∈𝓝 x :=
      ((hC x X).continuousAt (Oo.mem_nhds X)).tendsto.eventually (isOpen_Iio.eventually_mem H)
    obtain ⟨y,Y,P⟩ := mem_closure_iff_nhds.mp K _ T
    exact (lt_irrefl _ (P.2.trans (show h y<0 from Y)))
  · intro H
    rcases eq_or_lt_of_le H with Z|Z
    · obtain ⟨D,N⟩ := edge x X Z.symm
      let A := fderiv ℝ h x
      have nonzero : ∃ v : E,A v≠0 := by
        by_contra Q
        push Not at Q
        exact N (ContinuousLinearMap.ext fun v=>Q v)
      obtain ⟨v,V⟩ := nonzero
      have positive : ∃ w : E,0<A w := by
        rcases lt_or_gt_of_ne V with V|V
        · refine ⟨-v,?_⟩
          rw [map_neg]
          exact neg_pos.mpr V
        · exact ⟨v,V⟩
      obtain ⟨w,P⟩ := positive
      let c (t : ℝ) := x+t•w
      have c0 : c 0=x := by simp [c]
      have cD : HasDerivAt c w 0 := by
        simpa only [c,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
      have cC : ContinuousAt c (0:ℝ) := cD.continuousAt
      have j := D.hasFDerivAt.comp_hasDerivAt_of_eq 0 cD c0.symm
      have E0 : (h∘c) 0=0 := by
         change h (c 0)=0
         rw [c0]
         exact Z.symm
      have signs := (actualS1_same_positive_derivative_pays_signed_local_crossing
        (h∘c) 0 (A w) j P E0).2
      apply mem_closure_iff_nhds.mpr
      intro V VV
      have nearO : ∀ᶠ t in 𝓝 (0:ℝ),c t∈O :=
        cC.tendsto.eventually (by rw [c0]; exact Oo.eventually_mem X)
      have nearV : ∀ᶠ t in 𝓝 (0:ℝ),c t∈V := cC.tendsto.eventually (by rw [c0]; exact VV)
      obtain ⟨t,O',V',T⟩ := ((nearO.filter_mono nhdsWithin_le_nhds).and
        ((nearV.filter_mono nhdsWithin_le_nhds).and signs)).exists
      exact ⟨c t,V',O',T⟩
    · exact subset_closure ⟨X,Z⟩

/-- In any true open transversal quotient chart, closure of the
actual visible fibres is tested in the same chart. This is why
the canonical closed visible base does not depend on a chosen
representative or a choice of horizon boundary chart. -/
theorem actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
    {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    (β : X→Q) (B : Topology.IsOpenEmbedding β) (D : Set Q) (x : X) :
    β x∈closure D ↔ x∈closure (β ⁻¹' D) := by
  constructor
  · intro H
    apply mem_closure_iff_nhds.mpr
    intro U UU
    obtain ⟨O,OU,Oo,xO⟩ := _root_.mem_nhds_iff.mp UU
    have Z := (B.isOpenMap O Oo).mem_nhds ⟨x,xO,rfl⟩
    obtain ⟨y,⟨w,W,rfl⟩,Y⟩ := mem_closure_iff_nhds.mp H _ Z
    exact ⟨w,OU W,Y⟩
  · intro H
    apply mem_closure_iff_nhds.mpr
    intro V VV
    obtain ⟨w,W,Dw⟩ := mem_closure_iff_nhds.mp H _ (B.continuous.continuousAt.preimage_mem_nhds VV)
    exact ⟨β w,W,Dw⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_genuine_open_positive_gap_has_exact_closed_visible_base_in_the_same_window
#print axioms EMClassification.Tod4.actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
