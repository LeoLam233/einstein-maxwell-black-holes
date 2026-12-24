import TOD4_S1_ACTUAL_HALFSPACE_INWARD_MOLLIFIER_CONORMAL_R2
import TOD4_TOD5_S1_ACTUAL_MOVED_TRUE_CONE_PAYS_ONLY_LINEAR_HEIGHT_COST_BY_OLD_OBSERVER_PUSH_R2

open Set Filter Function MeasureTheory Topology
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

set_option maxHeartbeats 2300000 in
/-- The real inward mollifier keeps a quantitative temporal
conormal margin on the actual cone at its moved graph point.
Each contributing nearby graph conormal is tested in its own
true cone after paying a controlled observer push, before averaging.
This is stronger than freezing the old cone without a price. -/
theorem actualS1_true_inward_mollifier_retains_quarter_margin_on_a_moved_physical_unit_direction
    (u ρ : SpaceModel→ℝ) (k : Ix3) (ε : ℝ) (x : SpaceModel) (v : ℝ×SpaceModel)
    (g : SpaceModel→(ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ)
    (W : SpaceModel→ℝ×SpaceModel) (b : SpaceModel→ℝ)
    (m κ C a B d : ℝ) (m0 : 0≤m) (κ0 : 0<κ) (a0 : 0≤a) (B0 : 0≤B)
    (price : C≤2*a*κ) (ad : a*B*d≤m/4) (vN : ‖v‖=1)
    (ρI : Integrable ρ) (ρ0 : ∀ y,0≤ρ y) (mass : (∫ y : SpaceModel,ρ y)=1)
    (I : Integrable (fun y : SpaceModel=>ρ y • fderiv ℝ u (actualS1InwardCenter k ε x-y)))
    (D : HasFDerivAt (actualS1InwardMollifiedHeight u ρ k ε)
      (∫ y,ρ y • fderiv ℝ u (actualS1InwardCenter k ε x-y)) x)
    (G : ∀ᵐ y ∂(volume : Measure SpaceModel),ρ y≠0→
      let z := actualS1InwardCenter k ε x-y
      g y v v≤C*b y ∧ g y (W y) (W y)≤0 ∧ g y (W y) v=g y v (W y) ∧
        g y v (W y)≤-κ ∧ 0≤b y ∧ b y≤d ∧ a*b y*‖W y‖≤1/2 ∧
        (W y).1-fderiv ℝ u z (W y).2≤B ∧
        ∀ w : ℝ×SpaceModel,g y w w≤0→g y w (W y)<0→m*‖w‖≤w.1-fderiv ℝ u z w.2) :
    m/4≤v.1-fderiv ℝ (actualS1InwardMollifiedHeight u ρ k ε) x v.2 := by
  apply actualS1_same_frozen_conormal_average_keeps_strict_direction u ρ k ε x v.2 v.1 (m/4) mass ρI ρ0 I D
  filter_upwards [G] with y Y
  intro yρ
  let z := actualS1InwardCenter k ε x-y
  obtain ⟨loss,wt,sym,cross,b0,bd,small,sw,dual⟩ := Y yρ
  let L : (ℝ×SpaceModel)→L[ℝ]ℝ :=
    ContinuousLinearMap.fst ℝ ℝ SpaceModel-(fderiv ℝ u z).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  have P := actualS1_moved_original_cone_loses_at_most_old_observer_conormal_times_height
    (g y) v (W y) L (b y) C κ a m B b0 κ0 a0 price m0 loss wt sym cross vN small dual sw
  change m/2-a*B*b y≤v.1-fderiv ℝ u z v.2 at P
  have Q : a*B*b y≤m/4 := (mul_le_mul_of_nonneg_left bd (mul_nonneg a0 B0)).trans ad
  exact (show m/4≤m/2-a*B*b y by linarith only [Q]).trans P

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_true_inward_mollifier_retains_quarter_margin_on_a_moved_physical_unit_direction
