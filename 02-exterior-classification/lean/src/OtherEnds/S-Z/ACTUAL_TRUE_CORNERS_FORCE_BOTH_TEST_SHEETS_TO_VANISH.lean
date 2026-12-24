import TOD6_OTHER_END_ACTUAL_CORNER_NOT_ONE_ACTIVE_GERM
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Conversely, an independently verified physical corner at this point
cannot lie on only one of the two locally written sheets describing its
same selected side. This direction is needed to differentiate that corner
curve with the signed Hessians from a newly centered physical chart. -/
theorem other_end_actual_independent_true_corner_germ_forces_both_local_signed_constraints_zero
    (f g p q : SpaceModel → ℝ) (x : SpaceModel)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hp0 : p x=0) (hq0 : q x=0)
    (u w a b : SpaceModel)
    (hpu : fderiv ℝ p x u=1) (hqu : fderiv ℝ q x u=0) (hqw : fderiv ℝ q x w=1)
    (hfa : fderiv ℝ f x a=1) (hgb : fderiv ℝ g x b=1)
    (hfGe : 0 ≤ f x) (hgGe : 0 ≤ g x)
    (hSign : ∀ᶠ z in 𝓝 x, (0<f z ∧ 0<g z) ↔ (0<p z ∧ 0<q z)) :
    f x=0 ∧ g x=0 := by
  have hNot : ¬(0<f x ∧ 0<g x) := by
    intro h
    have h' := hSign.self_of_nhds.mp h
    exact (ne_of_gt h'.1) hp0
  constructor
  · by_contra h
    have hF : 0 < f x := lt_of_le_of_ne hfGe (Ne.symm h)
    have hG : g x=0 := le_antisymm (le_of_not_gt (fun k => hNot ⟨hF,k⟩)) hgGe
    apply other_end_actual_corner_germ_not_same_as_one_active p q g x u w b
      hp hq hg hp0 hq0 hG hpu hqu hqw hgb
    filter_upwards [hSign,hf.continuousAt (Ioi_mem_nhds hF)] with z hz hzf
    exact (and_iff_right hzf).symm.trans hz
  · by_contra h
    have hG : 0 < g x := lt_of_le_of_ne hgGe (Ne.symm h)
    have hF : f x=0 := le_antisymm (le_of_not_gt (fun k => hNot ⟨k,hG⟩)) hfGe
    apply other_end_actual_corner_germ_not_same_as_one_active p q f x u w a
      hp hq hf hp0 hq0 hF hpu hqu hqw hfa
    filter_upwards [hSign,hg.continuousAt (Ioi_mem_nhds hG)] with z hz hzg
    exact (and_iff_left hzg).symm.trans hz

end
end EMClassification
#print axioms EMClassification.other_end_actual_independent_true_corner_germ_forces_both_local_signed_constraints_zero
