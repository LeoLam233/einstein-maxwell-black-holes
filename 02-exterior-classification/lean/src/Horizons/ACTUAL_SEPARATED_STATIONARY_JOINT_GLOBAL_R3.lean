import TOD6_HORIZON_ACTUAL_SEPARATED_STATIONARY_JOINT_AT_ZERO_R3
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem original_actual_stationary_joint_continuity_from_zero_time
    (G : ℝ × X → X)
    (hZero : ∀ x, ContinuousAt G (0,x))
    (hFixed : ∀ t, Continuous (fun x => G (t,x)))
    (hAdd : ∀ t s x, G (t+s,x) = G (t,G (s,x))) :
    Continuous G := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  let K : ℝ × X → ℝ × X := fun z => (z.1-t,z.2)
  have hK : Continuous K := (continuous_fst.sub continuous_const).prodMk continuous_snd
  have hK0 : K (t,x) = (0,x) := by simp [K]
  have hc : ContinuousAt (fun z => G (t,G (K z))) (t,x) := by
    have hZero' := hZero x
    rw [←hK0] at hZero'
    exact (hFixed t).continuousAt.comp (hZero'.comp hK.continuousAt)
  have hEq : (fun z => G (t,G (K z))) = G := by
    funext z
    rcases z with ⟨s,w⟩
    change G (t,G (s-t,w)) = G (s,w)
    rw [←hAdd,show t+(s-t)=s by abel]
  rwa [hEq] at hc

end
end EMClassification
#print axioms EMClassification.original_actual_stationary_joint_continuity_from_zero_time