import TOD6_OTHER_END_ACTUAL_GLUE_PREFIXES_BELOW_STOP_R3
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Two original time-parametrized states that agree locally wherever
they meet cannot separate on a connected interval. This is the timed
version needed for oriented corner arclength, where there is no fixed
Cartesian plane projection to serve as the clock. -/
theorem other_end_actual_oriented_time_prefix_agrees_on_overlap
    (F G : ℝ → X) (a b : ℝ) (hab : a ≤ b) (h0 : F a = G a)
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hLocal : ∀ t ∈ Icc a b, F t = G t → F =ᶠ[𝓝[Icc a b] t] G) :
    EqOn F G (Icc a b) := by
  let I := ↥(Icc a b)
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let A : Set I := {t | F t.val = G t.val}
  have hFc : Continuous (fun t : I => F t.val) :=
    continuousOn_iff_continuous_domRestrict.mp hF
  have hGc : Continuous (fun t : I => G t.val) :=
    continuousOn_iff_continuous_domRestrict.mp hG
  have hClosed : IsClosed A := isClosed_eq hFc hGc
  have hOpen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hAt : Tendsto (Subtype.val : I → ℝ) (𝓝 t) (𝓝[Icc a b] t.val) := by
      rw [nhdsWithin]
      refine le_inf (continuous_subtype_val.continuousAt.tendsto) ?_
      apply le_principal_iff.mpr
      exact Filter.mem_map.mpr (Filter.Eventually.of_forall (fun s : I => s.property))
    exact hAt.eventually (hLocal t.val t.property ht)
  have hN : A.Nonempty := ⟨⟨a,⟨le_rfl,hab⟩⟩,h0⟩
  have hAll : A = univ := (show IsClopen A from ⟨hClosed,hOpen⟩).eq_univ hN
  intro t ht
  exact (show (⟨t,ht⟩ : I) ∈ A by rw [hAll]; exact mem_univ _)

end
end EMClassification
#print axioms EMClassification.other_end_actual_oriented_time_prefix_agrees_on_overlap
