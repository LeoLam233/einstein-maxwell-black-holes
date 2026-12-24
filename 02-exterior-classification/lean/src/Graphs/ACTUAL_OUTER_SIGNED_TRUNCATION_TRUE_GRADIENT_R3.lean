import TOD4_GRAPH_ACTUAL_OUTER_HEIGHT_FROM_SAME_RAY_AND_ENERGY_R2
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The two signs of the actual outer height truncation contribute
the same original gradient where the threshold is exceeded.
At either threshold the Frechet derivative of the truncation
vanishes when it exists, by an actual local extremum. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff
noncomputable section

theorem actualOuterGraph_same_signed_truncation_gradient
    (B : ℝ) (B₀ : 0<B) (u : SpaceModel→ℝ) (x : SpaceModel)
    (D : DifferentiableAt ℝ u x) :
    fderiv ℝ (actualOuterSignedHeightTruncation B u) x=
      if B < |u x| then fderiv ℝ u x else 0 := by
  let w := actualOuterSignedHeightTruncation B u
  have C := D.continuousAt
  by_cases H : B<u x
  · have Ev : w=ᶠ[𝓝 x] (fun y=>u y-B) := by
      filter_upwards [C.tendsto.eventually (Ioi_mem_nhds H)] with y Y
      have P : 0≤u y-B := sub_nonneg.mpr Y.le
      have N : -u y-B≤0 := by linarith only [B₀,Y]
      simp only [w,actualOuterSignedHeightTruncation,max_eq_left P,max_eq_right N,sub_zero]
    have P : B < |u x| := by rwa [abs_of_pos (B₀.trans H)]
    rw [ite_eq_left P,Ev.fderiv_eq,(D.hasFDerivAt.sub_const B).fderiv]
  · by_cases L : u x< -B
    · have Ev : w=ᶠ[𝓝 x] (fun y=>u y+B) := by
        filter_upwards [C.tendsto.eventually (Iio_mem_nhds L)] with y Y
        have P : u y-B≤0 := by linarith only [B₀,Y]
        have N : 0≤-u y-B := by linarith only [Y]
        simp only [w,actualOuterSignedHeightTruncation,max_eq_right P,max_eq_left N]
        ring
      have P : B < |u x| := by
        rw [abs_of_neg (L.trans (by linarith only [B₀]))]
        linarith only [L]
      rw [ite_eq_left P,Ev.fderiv_eq,(D.hasFDerivAt.add_const B).fderiv]
    · have hb : -B≤u x := le_of_not_gt L
      have ht : u x≤B := le_of_not_gt H
      rw [ite_eq_right (not_lt_of_ge (abs_le.mpr ⟨hb,ht⟩))]
      by_cases hB : u x=B
      · have R : -B<u x := by rw [hB]; linarith
        have Z : w x=0 := by simp [w,actualOuterSignedHeightTruncation,hB,show -B-B≤0 by linarith]
        have minw : IsLocalMin w x := by
          filter_upwards [C.tendsto.eventually (Ioi_mem_nhds R)] with y Y
          have N : -u y-B≤0 := by linarith only [Y]
          rw [Z]
          change 0≤max (u y-B) 0-max (-u y-B) 0
          rw [max_eq_right N,sub_zero]
          exact le_max_right _ _
        exact minw.fderiv_eq_zero
      · by_cases hN : u x= -B
        · have R : u x<B := by rw [hN]; linarith
          have Z : w x=0 := by
            have W : -B-B≤0 := by linarith
            simp [w,actualOuterSignedHeightTruncation,hN,W]
          have maxw : IsLocalMax w x := by
            filter_upwards [C.tendsto.eventually (Iio_mem_nhds R)] with y Y
            have P : u y-B≤0 := sub_nonpos.mpr Y.le
            rw [Z]
            change max (u y-B) 0-max (-u y-B) 0≤0
            rw [max_eq_right P,zero_sub]
            exact neg_nonpos.mpr (le_max_right _ _)
          exact maxw.fderiv_eq_zero
        · have R : u x<B := lt_of_le_of_ne ht hB
          have S : -B<u x := lt_of_le_of_ne hb (Ne.symm hN)
          have E : w=ᶠ[𝓝 x] 0 := by
            filter_upwards [C.tendsto.eventually (Iio_mem_nhds R),
              C.tendsto.eventually (Ioi_mem_nhds S)] with y Y Z
            have P : u y-B≤0 := sub_nonpos.mpr Y.le
            have N : -u y-B≤0 := by linarith only [Z]
            simp only [w,actualOuterSignedHeightTruncation,max_eq_right P,max_eq_right N,sub_self,Pi.zero_apply]
          rw [E.fderiv_eq]
          exact (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOuterGraph_same_signed_truncation_gradient
