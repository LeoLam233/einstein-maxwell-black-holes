import TOD6_OTHER_END_ACTUAL_TRANSLATION_TWO_NULL_GAP_SPACELIKE_R3
import TOD2_ANY_END_KID_ACTUAL_NATIVE_LAPSE_SHIFT_UNIFORM_LIMIT_R4
namespace EMClassification
noncomputable section

/-- The true lower-slot end translation is nonzero in exactly the
same lapse and raised shift, so nonspacelikeness forbids it from
annihilating two distinct normalized future null lines. -/
theorem other_end_actual_nonzero_causal_native_limit_excludes_two_distinct_normals
    (Tlim : Ix4 → ℝ) (hnz : Tlim ≠ 0) (u v : SpaceModel)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hC : ‖(WithLp.toLp 2 (fun i : Ix3 => Tlim i.succ) : SpaceModel)‖ ≤ |(-Tlim 0)|)
    (hU : inner ℝ (WithLp.toLp 2 (fun i : Ix3 => Tlim i.succ)) u = -Tlim 0)
    (hV : inner ℝ (WithLp.toLp 2 (fun i : Ix3 => Tlim i.succ)) v = -Tlim 0) : u = v := by
  let Y : SpaceModel := WithLp.toLp 2 (fun i : Ix3 => Tlim i.succ)
  have hNV : -Tlim 0 ≠ 0 ∨ Y ≠ 0 := by
    by_contra! h
    obtain ⟨hn,hy⟩ := h
    apply hnz
    funext i
    refine Fin.cases (neg_eq_zero.mp hn) (fun j : Ix3 => ?_) i
    have hJ := congrArg (fun a : SpaceModel => a j) hy
    exact hJ
  by_contra hne
  exact (not_lt_of_ge hC) (other_end_actual_translation_orthogonal_to_two_distinct_unit_directions_is_spacelike
    (-Tlim 0) Y u v hu hv hne hNV hU hV)

end
end EMClassification
#print axioms EMClassification.other_end_actual_nonzero_causal_native_limit_excludes_two_distinct_normals
