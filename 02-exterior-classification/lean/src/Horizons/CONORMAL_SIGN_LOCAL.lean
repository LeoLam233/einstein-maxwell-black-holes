import TOD6_HORIZON_SCREEN_PARAMETER_COMPRESS_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- A local conormal orientation changes the product flux by one
constant sign and hence does not affect its vanishing. -/
theorem horizon_conormal_sign_locally_constant
    {X : Type*} [TopologicalSpace X] {x : X} {κ : X → ℝ}
    (hκ : ContinuousAt κ x) (ht : κ x ≠ 0) :
    ∀ᶠ y in 𝓝 x, |κ y| / κ y = |κ x| / κ x := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · have hN : ∀ᶠ y in 𝓝 x, κ y < 0 :=
      hκ.tendsto.eventually (isOpen_Iio.mem_nhds hn)
    filter_upwards [hN] with y hy
    rw [abs_of_neg hy,abs_of_neg hn,neg_div,neg_div,div_self hy.ne,div_self hn.ne]
  · have hP : ∀ᶠ y in 𝓝 x, 0 < κ y :=
      hκ.tendsto.eventually (isOpen_Ioi.mem_nhds hp)
    filter_upwards [hP] with y hy
    rw [abs_of_pos hy,abs_of_pos hp,div_self hy.ne',div_self hp.ne']

theorem horizon_screenCompression_zero_shift (x : SpaceModel) (k : ℝ) :
    horizonScreenCompression 0 (x + k • nullAreaWrittenAxis 0) =
      horizonScreenCompression 0 x := by
  rw [map_add,map_smul,(horizonScreenCompression_apply_axis 0).1,zero_smul,smul_zero,add_zero]

end
end EMClassification
#print axioms EMClassification.horizon_conormal_sign_locally_constant
#print axioms EMClassification.horizon_screenCompression_zero_shift
