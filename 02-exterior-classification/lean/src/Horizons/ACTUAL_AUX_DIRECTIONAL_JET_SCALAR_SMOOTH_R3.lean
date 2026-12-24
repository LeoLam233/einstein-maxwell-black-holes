import TOD6_HORIZON_GENERATOR_TRUE_AUXILIARY_NULL_SPEED_NORMALIZATION_R7

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

/-- Finite coefficient read for the derivative of the auxiliary
bilinear form. This uses only scalar fderiv smoothness, avoiding
higher nested operator norm instances in a three-slot coefficient. -/
theorem horizon_auxiliary_directional_jet_coordinate_read
    (A : SpaceTimeModel → ChartBilinear) (x w : SpaceTimeModel)
    (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ A x w w w =
      ∑ i : Ix4, ∑ j : Ix4, w i * w j *
        fderiv ℝ (fun z => A z (eAxis i) (eAxis j)) x w := by
  let D := fderiv ℝ A x w
  have hh (i j : Ix4) :
      fderiv ℝ (fun z => A z (eAxis i) (eAxis j)) x w = D (eAxis i) (eAxis j) := by
    have h₀ := hA.hasFDerivAt.clm_apply (hasFDerivAt_const (eAxis i) x)
    have h₁ := h₀.clm_apply (hasFDerivAt_const (eAxis j) x)
    have h := congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L w) h₁.fderiv
    simpa only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      zero_apply,map_zero,zero_add,add_zero,D] using h
  simp_rw [hh]
  have expand (u v : SpaceTimeModel) :
      D u v = ∑ i : Ix4, ∑ j : Ix4, u i*v j*D (eAxis i) (eAxis j) := by
    conv_lhs => rw [← sum_smul_eAxis u,← sum_smul_eAxis v]
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact expand w w

theorem horizon_auxiliary_directional_jet_smooth_from_scalar
    (A : SpaceTimeModel → ChartBilinear) (q : GeodesicState)
    (hNear : ∀ᶠ x in 𝓝 q.1, DifferentiableAt ℝ A x)
    (hA : ∀ i j : Ix4, ContDiffAt ℝ ∞ (fun x => A x (eAxis i) (eAxis j)) q.1) :
    ContDiffAt ℝ ∞ (fun p : GeodesicState => fderiv ℝ A p.1 p.2 p.2 p.2) q := by
  let F := fun p : GeodesicState => ∑ i : Ix4, ∑ j : Ix4, p.2 i * p.2 j *
    fderiv ℝ (fun z => A z (eAxis i) (eAxis j)) p.1 p.2
  have hC₀ (i : Ix4) : ContDiffAt ℝ ∞ (fun p : GeodesicState => p.2 i) q := by
    change ContDiffAt ℝ ∞ ((axisRead i) ∘ (Prod.snd : GeodesicState → SpaceTimeModel)) q
    exact (axisRead i).contDiff.contDiffAt.comp q contDiffAt_snd
  have hTerm (i j : Ix4) : ContDiffAt ℝ ∞
      (fun p : GeodesicState => p.2 i * p.2 j *
        fderiv ℝ (fun z => A z (eAxis i) (eAxis j)) p.1 p.2) q := by
    have hD : ContDiffAt ℝ ∞ (fderiv ℝ (fun z => A z (eAxis i) (eAxis j))) q.1 :=
      (hA i j).fderiv_right (by simp)
    exact ((hC₀ i).mul (hC₀ j)).mul ((hD.comp q contDiffAt_fst).clm_apply contDiffAt_snd)
  have hF : ContDiffAt ℝ ∞ F q := by
    unfold F
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact hTerm i j
  apply hF.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually hNear] with r hr
  exact horizon_auxiliary_directional_jet_coordinate_read A r.1 r.2 hr

end
end EMClassification
#print axioms EMClassification.horizon_auxiliary_directional_jet_coordinate_read
#print axioms EMClassification.horizon_auxiliary_directional_jet_smooth_from_scalar
