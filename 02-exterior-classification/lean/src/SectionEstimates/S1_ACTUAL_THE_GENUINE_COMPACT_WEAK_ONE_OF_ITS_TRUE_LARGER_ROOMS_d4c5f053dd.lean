import TOD4_TOD5_S1_ACTUAL_FINITE_SAME_SELECTED_OLD_CUT_CONTACT_GERMS_PRODUCE_ONE_COMPACT_EMBEDDED_WEAK_GRAPH_ON_A_BUFFER

open Set Filter Function Topology Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 1700000 in
/-- Compactness of the actual closed weak graph provides
one common small band in the larger visible rooms. No
uniform band is inferred from continuity at just one center,
and the selected visible screen may be relatively closed. -/
theorem actualS1_true_compact_weak_height_has_one_common_thin_band_inside_its_actual_larger_time_rooms
    {Y ι : Type*} [TopologicalSpace Y]
    (B : Set Y) (BC : IsCompact B) (h : B→ℝ) (hC : Continuous h)
    (U : ι→Set Y) (J : ι→Set ℝ)
    (Uo : ∀ i,IsOpen (U i)) (Jo : ∀ i,IsOpen (J i))
    (rooms : ∀ y : B,∃ i,y.val∈U i∧h y∈J i) :
    ∃ ρ>0,∀ y : B,∃ i,y.val∈U i∧Icc (h y-ρ) (h y+ρ)⊆J i := by
  classical
  choose i data using rooms
  obtain ⟨r,r₀,R⟩ : ∃ r : B→ℝ,(∀ y,0<r y)∧∀ y,ball (h y) (r y)⊆J (i y) := by
    have H (y : B) : ∃ r>0,ball (h y) r⊆J (i y) :=
      Metric.mem_nhds_iff.mp ((Jo (i y)).mem_nhds (data y).2)
    choose r r₀ R using H
    exact ⟨r,r₀,R⟩
  let V (y : B) := (Subtype.val : B→Y) ⁻¹' (U (i y)) ∩ h ⁻¹' ball (h y) (r y/2)
  have Vopen (y : B) : IsOpen (V y) :=
    ((Uo (i y)).preimage continuous_subtype_val).inter (isOpen_ball.preimage hC)
  have v (y : B) : y∈V y := ⟨(data y).1,mem_ball_self (half_pos (r₀ y))⟩
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp BC
  obtain ⟨L,cover⟩ := isCompact_univ.elim_finite_subcover V Vopen
    (fun y _=>mem_iUnion.mpr ⟨y,v y⟩)
  have lower (T : Finset B) : ∃ a>0,∀ y∈T,a≤r y/2 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,fun y Y=>False.elim ((Finset.notMem_empty y) Y)⟩
    | @insert y T Y IH =>
      obtain ⟨a,a₀,K⟩ := IH
      refine ⟨min (r y/2) a,lt_min (half_pos (r₀ y)) a₀,?_⟩
      intro t T
      rcases Finset.mem_insert.mp T with E|E
      · rw [E]
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (K t E)
  obtain ⟨ρ,ρ₀,LR⟩ := lower L
  refine ⟨ρ,ρ₀,?_⟩
  intro y
  obtain ⟨z,Z⟩ := mem_iUnion.mp (cover (mem_univ y))
  obtain ⟨Z',Y⟩ := mem_iUnion.mp Z
  refine ⟨i z,Y.1,?_⟩
  intro t T
  apply R z
  have hYZ : |h y-h z|<r z/2 := by simpa [mem_ball,Real.dist_eq] using Y.2
  have δ : |t-h y|≤ρ := abs_le.mpr
    ⟨by linarith only [T.1],by linarith only [T.2]⟩
  rw [mem_ball,Real.dist_eq]
  have E : |t-h z|≤|t-h y|+|h y-h z| := by
    have E := abs_add_le (t-h y) (h y-h z)
    rwa [show t-h y+(h y-h z)=t-h z by ring] at E
  linarith only [E,hYZ,δ,LR z Z']

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_compact_weak_height_has_one_common_thin_band_inside_its_actual_larger_time_rooms

