import TOD6_OTHER_END_ACTUAL_SPACELIKE_TRANSLATION_THREE_PLANES_R3
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*}

/-- Strict transverse spacelikeness transfers from the one actual
asymptotic translation to the original end's h-unit normal. Here dual v
is the original inverse-cut-metric vector h⁻¹ v. -/
theorem other_end_actual_fixed_plane_normal_margin_from_native_limits
    (l : Filter X) (N : X → ℝ) (Y : X → SpaceModel) (dual : X → SpaceModel)
    (Nlim : ℝ) (Ylim v : SpaceModel)
    (hN : Tendsto N l (𝓝 Nlim)) (hY : Tendsto Y l (𝓝 Ylim))
    (hD : Tendsto dual l (𝓝 v))
    (hPos : |Nlim| * ‖v‖ < inner ℝ Ylim v) :
    ∀ᶠ x in l, |N x| * Real.sqrt (inner ℝ v (dual x)) < inner ℝ (Y x) v := by
  have hD' : Tendsto (fun x => inner ℝ v (dual x)) l (𝓝 (inner ℝ v v)) :=
    ((innerSL ℝ v).continuous.continuousAt.tendsto.comp hD)
  have hRoot : Tendsto (fun x => Real.sqrt (inner ℝ v (dual x))) l (𝓝 ‖v‖) := by
    rw [←Real.sqrt_sq (norm_nonneg v), ←real_inner_self_eq_norm_sq]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hD'
  have hL : Tendsto (fun x => |N x| * Real.sqrt (inner ℝ v (dual x))) l
      (𝓝 (|Nlim| * ‖v‖)) := hN.abs.mul hRoot
  have hR : Tendsto (fun x => inner ℝ (Y x) v) l (𝓝 (inner ℝ Ylim v)) := by
    have h' : Tendsto (fun x => inner ℝ v (Y x)) l (𝓝 (inner ℝ v Ylim)) :=
      (innerSL ℝ v).continuous.continuousAt.tendsto.comp hY
    simpa only [real_inner_comm v] using h'
  exact hL.eventually_lt hR hPos

end
end EMClassification
#print axioms EMClassification.other_end_actual_fixed_plane_normal_margin_from_native_limits

