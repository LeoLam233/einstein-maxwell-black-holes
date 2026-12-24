import TOD6_OTHER_END_ACTUAL_THREE_NEARBY_PLANE_NORMALS
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A genuine open cap on projection axes contains an axis outside any
specified proper subspace. In the application the excluded line is the
radial limit of the same escaping original labels. -/
theorem other_end_actual_open_axis_cap_avoids_proper_submodule
    (U : Set X) (hU : IsOpen U) {x : X} (hx : x ∈ U)
    (K : Submodule ℝ X) (hK : K ≠ ⊤) : ∃ e ∈ U, e ∉ K := by
  by_cases hp : x ∈ K
  · have hw : ∃ w : X, w ∉ K := by
      by_contra! hn
      exact hK (eq_top_iff.mpr fun w _ => hn w)
    obtain ⟨w,hw⟩ := hw
    let path := fun t : ℝ => x+t • w
    have hCont : Continuous path := by fun_prop
    have hx₀ : path 0 ∈ U := by simpa [path] using hx
    have hEv : ∀ᶠ t in 𝓝 (0:ℝ), path t ∈ U :=
      hCont.continuousAt.eventually_mem (hU.mem_nhds hx₀)
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hEv
    let t := r/2
    have ht : 0 < t := half_pos hr
    have hT : t ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
      exact half_lt_self hr
    refine ⟨path t,hBall hT,?_⟩
    intro h
    have hW : t • w ∈ K := by
      have h' := K.sub_mem h hp
      change x+t • w-x ∈ K at h'
      simpa only [add_sub_cancel_left] using h'
    exact hw ((K.smul_mem_iff ht.ne').mp hW)
  · exact ⟨x,hx,hp⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_open_axis_cap_avoids_proper_submodule

