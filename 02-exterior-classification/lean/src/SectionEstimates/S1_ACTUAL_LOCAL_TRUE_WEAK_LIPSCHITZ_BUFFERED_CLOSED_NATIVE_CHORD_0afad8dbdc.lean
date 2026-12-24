import TOD4_TOD5_S1_ACTUAL_THE_SAME_CONTACT_LINE_NEEDS_ONLY_THE_ACTUAL_CLOSED_CHORD_IN_ITS_NATIVE_VISIBLE_SCREEN

open Set Filter Function Topology Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- One local metric price at every point of the same native
closed chord gives that price across the full chord. A greatest
already reachable endpoint exists by relative continuity;
continuing in its own short room pays the next real segment.
No differentiability of the weak height is assumed in this step. -/
theorem actualS1_true_relative_local_lipschitz_price_on_closed_chord_pastes_to_its_endpoints
    (f : ℝ→ℝ) (a b L : ℝ) (ab : a≤b) (C : ContinuousOn f (Icc a b))
    (localBound : ∀ t∈Icc a b,∀ᶠ s in 𝓝 t,s∈Icc a b→t≤s→|f s-f t|≤L*(s-t)) :
    |f b-f a|≤L*(b-a) := by
  let S := Icc a b
  let D : Set S := {t | |f t.val-f a|≤L*(t.val-a)}
  let K := Subtype.val '' D
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  have F : Continuous (fun t : S=>f t.val) := continuousOn_iff_continuous_domRestrict.mp C
  have dc : IsClosed D := isClosed_le (F.sub continuous_const).abs
    (continuous_const.mul (continuous_subtype_val.sub continuous_const))
  have Kc : IsCompact K := dc.isCompact.image continuous_subtype_val
  have read (t : ℝ) : t∈K↔t∈S∧|f t-f a|≤L*(t-a) := by
    constructor
    · rintro ⟨x,X,rfl⟩
      exact ⟨x.property,X⟩
    · rintro ⟨X,Y⟩
      exact ⟨⟨t,X⟩,Y,rfl⟩
  have ak : a∈K := (read a).mpr ⟨⟨le_rfl,ab⟩,by simp⟩
  obtain ⟨p,P,M⟩ := Kc.exists_isMaxOn ⟨a,ak⟩ continuous_id.continuousOn
  have PK := (read p).mp P
  have pb : p=b := by
    by_contra H
    have Pb : p<b := lt_of_le_of_ne PK.1.2 H
    obtain ⟨r,r₀,R⟩ := Metric.mem_nhds_iff.mp (localBound p PK.1)
    let d := min r (b-p)/2
    have d₀ : 0<d := half_pos (lt_min r₀ (sub_pos.mpr Pb))
    have dR : d<r := by
      have B : min r (b-p)≤r := min_le_left _ _
      dsimp only [d]
      linarith only [r₀,B]
    have db : d≤b-p := by
      have B : min r (b-p)≤b-p := min_le_right _ _
      dsimp only [d]
      linarith only [Pb,B]
    have qR : p+d∈ball p r := by
      rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos d₀]
      exact dR
    have qS : p+d∈S := ⟨by linarith only [PK.1.1,d₀],by linarith only [db]⟩
    have pq : p≤p+d := le_add_of_nonneg_right d₀.le
    have qf := R qR qS pq
    have qK : p+d∈K := (read _).mpr ⟨qS,by
      calc
        _=|(f (p+d)-f p)+(f p-f a)| := by congr 1; ring
        _≤|f (p+d)-f p|+|f p-f a| := abs_add_le _ _
        _≤L*((p+d)-p)+L*(p-a) := add_le_add qf PK.2
        _=_ := by ring⟩
    exact (not_lt_of_ge (M qK)) (lt_add_of_pos_right p d₀)
  exact pb ▸ PK.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_relative_local_lipschitz_price_on_closed_chord_pastes_to_its_endpoints
