import TOD6_OTHER_END_ACTUAL_TWO_CUT_ROWS_DUAL_OR_SAME_POSITIVE_RAY_R2
import TOD6_OTHER_END_ACTUAL_WRITTEN_CORNER_GERM_PRESSURE_OVERLAP
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

theorem other_end_actual_same_sector_written_pressures_allow_coincident_cut_rays
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel)
    (f g a b : SpaceModel → ℝ) (x e t : SpaceModel)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (h0f : f x = 0) (h0g : g x = 0) (h0a : a x = 0) (h0b : b x = 0)
    (hSame : ∀ᶠ y in 𝓝 x, (0 < f y ∧ 0 < g y) ↔ (0 < a y ∧ 0 < b y))
    (hFe : 0 < fderiv ℝ f x e) (hGe : 0 < fderiv ℝ g x e)
    (hAt : 0 < fderiv ℝ a x t) (hBt : 0 < fderiv ℝ b x t)
    (hP : otherEndWrittenInwardPairing I f U x = otherEndWrittenInwardPairing I g U x) :
    otherEndWrittenInwardPairing I a U x = otherEndWrittenInwardPairing I f U x := by
  have hL := other_end_actual_two_cut_rows_dual_or_same_positive_ray
    (fderiv ℝ f x).toLinearMap (fderiv ℝ g x).toLinearMap e hFe hGe
  have hR := other_end_actual_two_cut_rows_dual_or_same_positive_ray
    (fderiv ℝ a x).toLinearMap (fderiv ℝ b x).toLinearMap t hAt hBt
  have h1 (v : SpaceModel) (hF : 0 < fderiv ℝ f x v) (hG : 0 < fderiv ℝ g x v) :
      0 ≤ fderiv ℝ a x v :=
    (other_end_actual_same_two_signed_germs_weak_first_order_sector
      f g a b x v hf hg ha hb h0f h0g h0a h0b hSame hF hG).1
  have h2 (v : SpaceModel) (hA : 0 < fderiv ℝ a x v) (hB : 0 < fderiv ℝ b x v) :
      0 ≤ fderiv ℝ f x v :=
    (other_end_actual_same_two_signed_germs_weak_first_order_sector
      a b f g x v ha hb hf hg h0a h0b h0f h0g (hSame.mono fun _ h => h.symm) hA hB).1
  rcases hL with ⟨u,w,hFu,hGu,hFw,hGw⟩ | ⟨c,hc,hcG⟩
  · rcases hR with ⟨p,q,hAp,hBp,hAq,hBq⟩ | ⟨c,hc,hcB⟩
    · exact (other_end_actual_two_written_corner_germs_same_pressure I U f g a b x u w p q
        hf hg ha hb h0f h0g h0a h0b hSame hFu hGu hFw hGw hAp hBp hAq hBq hP).1
    · let p := (fderiv ℝ a x t)⁻¹ • t
      have hp : fderiv ℝ a x p = 1 := by
        dsimp only [p]; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hAt.ne']
      obtain ⟨c',hc',hEq⟩ := other_end_actual_one_active_positive_dual_is_same_ray
        (fderiv ℝ a x).toLinearMap (fderiv ℝ f x).toLinearMap p e hp hFe.ne'
        (fun v hV => h2 v hV (by
          rw [show fderiv ℝ b x v = c*fderiv ℝ a x v from hcB v]
          exact mul_pos hc hV))
      exact other_end_actual_signed_pressure_intrinsic_positive_scale I a f U x c' hc' hEq
  · let p := (fderiv ℝ f x e)⁻¹ • e
    have hp : fderiv ℝ f x p = 1 := by
      dsimp only [p]; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hFe.ne']
    obtain ⟨c',hc',hEq⟩ := other_end_actual_one_active_positive_dual_is_same_ray
      (fderiv ℝ f x).toLinearMap (fderiv ℝ a x).toLinearMap p t hp hAt.ne'
      (fun v hV => h1 v hV (by
        rw [show fderiv ℝ g x v = c*fderiv ℝ f x v from hcG v]
        exact mul_pos hc hV))
    exact (other_end_actual_signed_pressure_intrinsic_positive_scale I f a U x c' hc' hEq).symm

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_sector_written_pressures_allow_coincident_cut_rays
