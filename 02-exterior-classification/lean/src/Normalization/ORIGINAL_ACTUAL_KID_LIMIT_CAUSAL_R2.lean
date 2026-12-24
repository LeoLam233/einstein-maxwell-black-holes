import TOD2_NORM_ORIGINAL_ACTUAL_LOWER_CONE_AT_END_R2

/-! A nonzero limit of the actual global lower Killing rows
has positive future lapse and lies in the flat future cone.
Only the limiting h⁻¹ is flat. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option maxRecDepth 4050
set_option maxHeartbeats 1350000
local notation "E" => SpaceModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_original_KID_limit_is_future
    (H : ClassificationInput (M:=M) (S:=S)) (u : E) (hu : ‖u‖=1) (z : Ix4→ℝ)
    (nz : z≠0)
    (lim : Tendsto (fun r:ℝ=>H.normOriginalGlobalKillingRows (r • u)) atTop (𝓝 z)) :
    z 0<0 ∧ (∑i:Ix3,(z i.succ)^2)≤(z 0)^2 := by
  obtain ⟨R,_,C,_,Mat⟩ := H.norm_original_inverse_spatial_end_uniform_identity_rate
  obtain ⟨R',_,Cau⟩ := H.norm_original_actual_covariant_Killing_cut_cone
  let α := H.selectedEnd.exponent
  let k := fun r:ℝ=>(H.endMetric (r • u))⁻¹
  let X := fun r:ℝ=>H.normOriginalGlobalKillingRows (r • u)
  have ha : 0<α := H.selectedEnd.af.1
  have n (r:ℝ) (hp:0<r) : ‖r • u‖=r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hu,mul_one]
  have m (i j:Ix3) : Tendsto (fun r=>k r i j) atTop (𝓝 (if i=j then 1 else 0)) := by
    let v : ℝ := if i=j then 1 else 0
    have a : Tendsto (fun r:ℝ=>C*r^(-α:ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop ha).const_mul C
    have b : Tendsto (fun r=>k r i j-v) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ a
      filter_upwards [eventually_gt_atTop (max R 0)] with r hr
      have p : 0<r := (le_max_right _ _).trans_lt hr
      have CE := Mat (r • u) (by rw [n r p];exact (le_max_left _ _).trans_lt hr) i j
      rw [n r p] at CE
      simpa only [Real.norm_eq_abs] using CE
    simpa only [sub_add_cancel,zero_add] using b.add (tendsto_const_nhds (x:=v))
  have future : ∀ᶠ r:ℝ in atTop,X r 0≤0 ∧ normOriginalLowerConePair (k r) (X r)≤0 := by
    filter_upwards [eventually_gt_atTop (max R' 0)] with r hr
    have h := Cau (r • u) (by
      rw [n r ((le_max_right _ _).trans_lt hr)]
      exact (le_max_left _ _).trans_lt hr)
    exact ⟨h.1.le,h.2.le⟩
  have W := norm_actual_lower_cone_at_flat_limit k X z m lim future
  refine ⟨lt_of_le_of_ne W.1 (fun hz=>?_),W.2⟩
  apply nz
  apply norm_actual_opposite_lower_causal_vectors_zero z W
  constructor
  · change -z 0≤0
    rw [hz,neg_zero]
  · change (∑i:Ix3,(-z i.succ)^2)≤(-z 0)^2
    simpa only [neg_sq] using W.2

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_original_KID_limit_is_future

