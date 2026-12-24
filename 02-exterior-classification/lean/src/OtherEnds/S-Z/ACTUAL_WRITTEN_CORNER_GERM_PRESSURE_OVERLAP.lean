import TOD6_OTHER_END_ACTUAL_DOUBLE_SECTOR_EXTREME_RAYS_INTRINSIC_R2
import TOD6_OTHER_END_ACTUAL_SAME_SIGNED_GERMS_FIRST_ORDER_SECTOR_R2
import TOD6_OTHER_END_ACTUAL_SIGNED_PRESSURE_INTRINSIC_POSITIVE_SCALE
open Set Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- At the same actual corner, two local signed descriptions of the
same exterior sector give the same pressure (even if the sheets are
swapped). This is an overlap rule for the physically normalized
pairing, not an identification of the collar defining functions. -/
theorem other_end_actual_two_written_corner_germs_same_pressure
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel)
    (f g a b : SpaceModel → ℝ) (x u w p q : SpaceModel)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (h0f : f x = 0) (h0g : g x = 0) (h0a : a x = 0) (h0b : b x = 0)
    (hSame : ∀ᶠ y in 𝓝 x, (0 < f y ∧ 0 < g y) ↔ (0 < a y ∧ 0 < b y))
    (hFu : fderiv ℝ f x u = 1) (hGu : fderiv ℝ g x u = 0)
    (hFw : fderiv ℝ f x w = 0) (hGw : fderiv ℝ g x w = 1)
    (hAp : fderiv ℝ a x p = 1) (hBp : fderiv ℝ b x p = 0)
    (hAq : fderiv ℝ a x q = 0) (hBq : fderiv ℝ b x q = 1)
    (hP : otherEndWrittenInwardPairing I f U x = otherEndWrittenInwardPairing I g U x) :
    otherEndWrittenInwardPairing I a U x = otherEndWrittenInwardPairing I f U x ∧
      otherEndWrittenInwardPairing I b U x = otherEndWrittenInwardPairing I f U x := by
  rcases other_end_actual_double_sector_positive_rays_are_intrinsic
    (fderiv ℝ f x).toLinearMap (fderiv ℝ g x).toLinearMap
    (fderiv ℝ a x).toLinearMap (fderiv ℝ b x).toLinearMap u w p q
    hFu hGu hFw hGw hAp hBp hAq hBq
    (fun v hp hq => other_end_actual_same_two_signed_germs_weak_first_order_sector
      f g a b x v hf hg ha hb h0f h0g h0a h0b hSame hp hq)
    (fun v hp hq => other_end_actual_same_two_signed_germs_weak_first_order_sector
      a b f g x v ha hb hf hg h0a h0b h0f h0g (hSame.mono fun _ h => h.symm) hp hq)
    with ⟨c,d,hc,hd,hcA,hdB⟩ | ⟨c,d,hc,hd,hcA,hdB⟩
  · exact ⟨(other_end_actual_signed_pressure_intrinsic_positive_scale I f a U x c hc hcA).symm,
      (other_end_actual_signed_pressure_intrinsic_positive_scale I g b U x d hd hdB).symm.trans hP.symm⟩
  · exact ⟨(other_end_actual_signed_pressure_intrinsic_positive_scale I g a U x c hc hcA).symm.trans hP.symm,
      (other_end_actual_signed_pressure_intrinsic_positive_scale I f b U x d hd hdB).symm⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_two_written_corner_germs_same_pressure
