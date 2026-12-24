import TOD4_GRAPH_APPENDIX_ACTUAL_DILATION_SOURCE_R4
import TOD6_HORIZON_LOCAL_LIPSCHITZ_GAP_EXTENSION_R2

/-! Both signs use one bounded extension of the same rescaled
quotient. The extension agrees in a whole buffer, and the weak
gradients on the working ball are the actual original derivatives. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section

theorem actualGraph_dilation_lipschitz (z : SpaceModel) (r : ℝ) (hr : 0<r) :
    LipschitzWith ⟨r,hr.le⟩ (actualGraphDilate z r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,actualGraphDilate,actualGraphDilate,add_sub_add_left_eq_sub,
    ←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  rfl

theorem actualGraph_one_actual_bounded_scaled_quotient
    (w : SpaceModel→ℝ) {C : NNReal} (hw : LipschitzWith C w)
    (z : SpaceModel) (r t t' l S : ℝ) (hr : 0<r) (htt : t<t') (hl : l≤S)
    (hW : ∀ x∈closedBall z (r*t'),w x∈Icc l S) :
    ∃ (W : SpaceModel→ℝ) (K : NNReal),LipschitzWith K W ∧ (∀ x,W x∈Icc l S) ∧
      EqOn W (w ∘ actualGraphDilate z r) (closedBall (0:SpaceModel) t') ∧
      ∀ᵐ y ∂(volume : Measure SpaceModel), y∈closedBall (0:SpaceModel) t →
        ∀ a : SpaceModel,fderiv ℝ W y a=r*fderiv ℝ w (actualGraphDilate z r y) a := by
  let J := actualGraphDilate z r
  let U := w ∘ J
  let V := fun x=>U x-l
  let K : NNReal := C*⟨r,hr.le⟩
  have hL : LipschitzWith K U := hw.comp (actualGraph_dilation_lipschitz z r hr)
  have hNeg : LipschitzWith K (fun x=>-U x) := by
    simpa only [zero_sub] using horizon_lipschitz_const_sub U 0 hL
  have hV := horizon_lipschitz_const_sub (fun x=>-U x) (-l) hNeg
  have eV : (fun x=>-l- -U x)=V := by
    funext x
    unfold V
    ring
  rw [eV] at hV
  have hRange (y : SpaceModel) (hy : y∈closedBall (0:SpaceModel) t') :
      V y∈Icc 0 (S-l) := by
    have Y : ‖y‖≤t' := by simpa only [mem_closedBall,dist_zero_right] using hy
    have H : J y∈closedBall z (r*t') := by
      rw [mem_closedBall,dist_eq_norm,show J y-z=r • y by
        simp [J,actualGraphDilate],norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left Y hr.le
    have q := hW _ H
    exact ⟨sub_nonneg.mpr q.1,sub_le_sub_right q.2 _⟩
  obtain ⟨V₀,h₀,he,hB⟩ :=
    horizon_bounded_real_lipschitz_extension hV.lipschitzOnWith (sub_nonneg.mpr hl) hRange
  let W := fun y=>V₀ y+l
  have eq : EqOn W U (closedBall (0:SpaceModel) t') := by
    intro y hy
    change V₀ y+l=U y
    rw [he hy]
    dsimp only [V]
    ring
  have lip : LipschitzWith K W := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [W,Real.dist_eq,add_sub_add_right_eq_sub] using h₀.dist_le_mul x y
  refine ⟨W,K,lip,?_,eq,?_⟩
  · intro y
    exact ⟨by linarith only [(hB y).1],by linarith only [(hB y).2]⟩
  filter_upwards [hL.ae_differentiableAt (μ:=(volume : Measure SpaceModel))] with y hy hyt a
  have hY : y∈ball (0:SpaceModel) t' := closedBall_subset_ball htt hyt
  have germ : W=ᶠ[𝓝 y] U := ((isOpen_ball.eventually_mem hY)).mono
    (fun x hx=>eq (ball_subset_closedBall hx))
  have Ue : U ∘ actualGraphUndilate z r=w := by
    funext z'
    change w (actualGraphDilate z r (actualGraphUndilate z r z'))=w z'
    rw [actualGraph_undilation_dilation z hr.ne']
  have d := actualGraph_dilated_test_derivative z y hr.ne' U hy a
  rw [Ue] at d
  rw [germ.fderiv_eq]
  have d' := (eq_div_iff hr.ne').mp d
  simpa only [mul_comm] using d'.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_dilation_lipschitz
#print axioms EMClassification.Tod4.actualGraph_one_actual_bounded_scaled_quotient