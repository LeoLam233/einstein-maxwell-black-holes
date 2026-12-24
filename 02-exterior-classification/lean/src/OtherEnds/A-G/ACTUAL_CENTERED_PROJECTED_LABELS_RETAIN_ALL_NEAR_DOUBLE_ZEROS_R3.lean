import TOD6_OTHER_END_ACTUAL_PROJECTED_GEOMETRY_FROM_SIGNED_ROOM_R7
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Nearby simultaneous zeros of the very two signed fields lie on the
same lifted maximum graph, with both sheet heights equal. This is the
local step for transporting the chosen component along its corner curve. -/
theorem other_end_actual_projected_section_retains_all_native_double_zeros
    (x : SpaceModel) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel)
    (f g : SpaceModel → ℝ) (s t : LabelPlane → ℝ) (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ)
    (hRoom : ∀ y ∈ ball 0 δ,
      s y ∈ Ioo (-τ) τ ∧ t y ∈ Ioo (-τ) τ ∧
      f (x+E (y,s y))=0 ∧ g (x+E (y,t y))=0 ∧
      StrictMonoOn (fun z => f (x+E (y,z))) (Ioo (-τ) τ) ∧
      StrictMonoOn (fun z => g (x+E (y,z))) (Ioo (-τ) τ)) :
    let u := fun z => (E.symm (z-x)).1
    ∀ᶠ z in 𝓝 x, f z=0 → g z=0 →
      u z ∈ ball 0 δ ∧ s (u z)=t (u z) ∧ z=x+E (u z,max (s (u z)) (t (u z))) := by
  intro u
  let Ψ (z : SpaceModel) := E.symm (z-x)
  have hΨ : Continuous Ψ := E.symm.continuous.comp (continuous_id.sub continuous_const)
  have hΨx : Ψ x = (0,0) := by simp only [Ψ,sub_self,map_zero,←Prod.zero_eq_mk]
  have hBox : (ball (0:LabelPlane) δ ×ˢ Ioo (-τ) τ) ∈ 𝓝 (Ψ x) := by
    rw [hΨx]
    exact (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨mem_ball_self hδ,neg_lt_zero.mpr hτ,hτ⟩
  filter_upwards [hΨ.continuousAt hBox] with z hz
  intro hF hG
  let a := u z
  let b := (Ψ z).2
  have hab : x+E (a,b)=z := by
    change x+E (E.symm (z-x))=z
    rw [E.apply_symm_apply]; abel
  obtain ⟨h₁,h₂,h₃,h₄,hm,hn⟩ := hRoom a hz.1
  have hb : b ∈ Ioo (-τ) τ := hz.2
  have hfs : b=s a := hm.injOn hb h₁ (by rw [hab,hF,h₃])
  have hgt : b=t a := hn.injOn hb h₂ (by rw [hab,hG,h₄])
  refine ⟨hz.1,hfs.symm.trans hgt,?_⟩
  change z=x+E (a,max (s a) (t a))
  rw [←hfs,←hgt,max_self,hab]

end
end EMClassification
#print axioms EMClassification.other_end_actual_projected_section_retains_all_native_double_zeros
