import TOD6_OTHER_END_ACTUAL_INTRINSIC_PRESSURE_READS_ACTIVE_MAX_ROOT_R2
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- A nonzero covector that is weakly positive in an open sector is
strictly positive at each point of that sector. -/
theorem other_end_actual_nonzero_row_positive_at_interior_of_weak_sector
    (L : SpaceModel →L[ℝ] ℝ) (w : SpaceModel) (hL : L ≠ 0)
    (h : ∀ᶠ v in 𝓝 w, 0 ≤ L v) : 0 < L w := by
  by_contra hn
  have hz : L w = 0 := le_antisymm (not_lt.mp hn) h.self_of_nhds
  obtain ⟨u,hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra! h0
    apply hL
    ext u
    exact h0 u
  let v := -(L u) • u
  have hv : L v < 0 := by
    dsimp only [v]
    rw [map_smul,smul_eq_mul,neg_mul]
    exact neg_neg_of_pos (mul_self_pos.mpr hu)
  let r := fun t : ℝ => w+t • v
  have hR : Continuous r := continuous_const.add (continuous_id.smul continuous_const)
  have hr : r 0 = w := by simp [r]
  have ht : Tendsto r (𝓝[Ioi (0:ℝ)] 0) (𝓝 w) := by
    have hT := (hR.continuousAt (x:=0)).tendsto
    rw [hr] at hT
    exact hT.mono_left nhdsWithin_le_nhds
  have hCl : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by
    rw [closure_Ioi]
    change (0:ℝ) ≤ 0
    exact le_rfl
  let _ : NeBot (𝓝[Ioi (0:ℝ)] 0) := mem_closure_iff_nhdsWithin_neBot.mp hCl
  have hE : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, 0 < t ∧ 0 ≤ L (r t) := by
    filter_upwards [self_mem_nhdsWithin,ht.eventually h] with t ht hq
    exact ⟨ht,hq⟩
  obtain ⟨t,ht0,hV⟩ := hE.exists
  change 0 ≤ L (w+t • v) at hV
  rw [map_add,hz,zero_add,map_smul,smul_eq_mul] at hV
  exact (not_le_of_gt (mul_neg_of_pos_of_neg ht0 hv)) hV

/-- All genuine continuations of the same two nonzero constraints
read the intrinsic pressure, before any fixed projection is chosen.
The inward vector from its definition is strictly inward for the
new fields by weak sector transfer and openness. -/
theorem other_end_actual_intrinsic_pressure_reads_any_exact_two_continued_fields
    {M : Type*} [TopologicalSpace M]
    (j : SpaceModel → M) (x w : SpaceModel) (A : Set M) (L : Filter M)
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel)
    (p : ℝ) (hj : ContinuousAt j x) (hP : OtherEndWrittenInwardPressureAt j x w L I U p)
    (f g : SpaceModel → ℝ) (hA : 𝓝[A] (j x) = L)
    (hS : ∀ᶠ y in 𝓝 x, j y ∈ A ↔ (0 < f y ∧ 0 < g y))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h0F : f x = 0) (h0G : g x = 0)
    (hNF : fderiv ℝ f x ≠ 0) (hNG : fderiv ℝ g x ≠ 0) :
    0 < fderiv ℝ f x w ∧ 0 < fderiv ℝ g x w ∧
    p = otherEndWrittenInwardPairing I f U x ∧ p = otherEndWrittenInwardPairing I g U x := by
  obtain ⟨B,a,b,hB,hT,ha0,hb0,ha,hb,haw,hbw,hpa,hpb⟩ := hP
  have hEq := other_end_actual_same_label_reads_equivalent_signed_tests j x B A
    (fun y => 0 < a y ∧ 0 < b y) (fun y => 0 < f y ∧ 0 < g y)
    hj (hB.trans hA.symm) hT hS
  have hAB : ∀ᶠ v in 𝓝 w, 0 ≤ fderiv ℝ f x v ∧ 0 ≤ fderiv ℝ g x v := by
    have hA' : ∀ᶠ v in 𝓝 w, 0 < fderiv ℝ a x v :=
      (fderiv ℝ a x).continuous.continuousAt (Ioi_mem_nhds haw)
    have hB' : ∀ᶠ v in 𝓝 w, 0 < fderiv ℝ b x v :=
      (fderiv ℝ b x).continuous.continuousAt (Ioi_mem_nhds hbw)
    filter_upwards [hA',hB'] with v hv hv'
    exact other_end_actual_same_two_signed_germs_weak_first_order_sector
      a b f g x v ha hb hf hg ha0 hb0 h0F h0G hEq hv hv'
  have hFW := other_end_actual_nonzero_row_positive_at_interior_of_weak_sector
    (fderiv ℝ f x) w hNF (hAB.mono fun _ h => h.1)
  have hGW := other_end_actual_nonzero_row_positive_at_interior_of_weak_sector
    (fderiv ℝ g x) w hNG (hAB.mono fun _ h => h.2)
  have hABP := hpa.symm.trans hpb
  refine ⟨hFW,hGW,?_,?_⟩
  · exact hpa.trans (other_end_actual_same_sector_written_pressures_allow_coincident_cut_rays
      I U a b f g x w w ha hb hf hg ha0 hb0 h0F h0G hEq haw hbw hFW hGW hABP).symm
  · exact hpa.trans (other_end_actual_same_sector_written_pressures_allow_coincident_cut_rays
      I U a b g f x w w ha hb hg hf ha0 hb0 h0G h0F
      (hEq.mono fun _ h => h.trans and_comm) haw hbw hGW hFW hABP).symm

end
end EMClassification
#print axioms EMClassification.other_end_actual_nonzero_row_positive_at_interior_of_weak_sector
#print axioms EMClassification.other_end_actual_intrinsic_pressure_reads_any_exact_two_continued_fields
