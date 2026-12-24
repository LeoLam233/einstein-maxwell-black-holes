import TOD4_GRAPH_FACE_ACTUAL_GENERAL_FLAT_QUADRATIC_R2
import TOD4_GRAPH_ACTUAL_FACE_FLAT_EXTENSION_DERIVATIVE_R3

/-! The original compact-face correction is smooth across the true
normal axis. All extended coordinate words are actual derivatives of
one and the same corrected scalar slot, not separate extensions at
different orders. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
theorem actualFace_general_flat_switch_smooth_on_axis_ball
    (χ : SpaceTimeModel→ℝ)
    (project : ∀ x,χ (actualFaceNormalProjection x)=χ x)
    (scaleχ : ∀ r:ℝ,0<r→∀ x,χ (r • x)=χ x)
    (smoothχ : ContDiffOn ℝ ∞ χ actualFacePositiveNormalSet)
    (f : SpaceTimeModel→ℝ) (O : Opens SpaceTimeModel) (p : SpaceTimeModel) (R : ℝ)
    (hp : actualGraphNormalRadius p=0) (ko : closedBall p R⊆O)
    (h : ContDiffOn ℝ ∞ f O)
    (flat : ∀ x∈closedBall p R,actualGraphNormalRadius x=0→∀ I : List Ix4,
      actualFaceAxisWord actualFaceAmbientAxis I f x=0) :
    ContDiffOn ℝ ∞ (fun x=>χ x*f x) (ball p R) := by
  let U := ball p R
  let V := O ⊓ actualFacePositiveNormalSet
  let g := fun x=>χ x*f x
  let W := fun (I : List Ix4) (x : SpaceTimeModel)=>if actualGraphNormalRadius x=0 then 0
    else actualFaceAxisWord actualFaceAmbientAxis I g x
  let dual : Ix4→(SpaceTimeModel→L[ℝ]ℝ) := fun i=>PiLp.proj 2 (fun _ : Ix4=>ℝ) i
  let A : List Ix4→SpaceTimeModel→(SpaceTimeModel→L[ℝ]ℝ) := fun I x=>∑ i : Ix4,W (i::I) x • dual i
  have vO : (V : Set SpaceTimeModel)⊆O := fun _ hx=>hx.1
  have hV : ContDiffOn ℝ ∞ g V :=
    (smoothχ.mono (fun _ hx=>hx.2)).mul (h.mono vO)
  choose C C₀ Q using actualFace_general_flat_switch_each_true_word_quadratic χ project scaleχ smoothχ f O p R hp ko h flat
  have dw (I : List Ix4) (x : SpaceTimeModel) (hx : x∈U) : HasFDerivAt (W I) (A I x) x := by
    by_cases h0 : actualGraphNormalRadius x=0
    · have W0 : W I x=0 := by simp [W,h0]
      have A0 : A I x=0 := by simp [A,W,h0]
      rw [A0]
      apply actualGraph_quadratic_flat_has_zero_fderiv _ _ (C I) (C₀ I) W0
      filter_upwards [isOpen_ball.eventually_mem hx] with y hy
      by_cases z0 : actualGraphNormalRadius y=0
      · simpa only [W,z0,ite_true,norm_zero] using
          (mul_nonneg (C₀ I) (sq_nonneg ‖y-x‖))
      · have pos := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm z0)
        have q := Q I y (ball_subset_closedBall hy) pos
        have b := actualFaceNormalRadius_le_distance_from_axis x y h0
        have m := pow_le_pow_left₀ pos.le b 2
        simpa only [W,z0,ite_false,Real.norm_eq_abs] using (q.trans (mul_le_mul_of_nonneg_left m (C₀ I)))
    · have pos : 0<actualGraphNormalRadius x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have xv : x∈V := ⟨ko (ball_subset_closedBall hx),pos⟩
      have K : W I=ᶠ[𝓝 x] actualFaceAxisWord actualFaceAmbientAxis I g :=
        (V.isOpen.eventually_mem xv).mono (fun y hy=>ite_eq_right (ne_of_gt hy.2))
      have dc := (actualFace_actualAxisWord_is_smooth actualFaceAmbientAxis I V g hV).contDiffAt
        (V.isOpen.mem_nhds xv)
      have t : fderiv ℝ (actualFaceAxisWord actualFaceAmbientAxis I g) x=A I x := by
        apply ContinuousLinearMap.ext
        intro z
        conv_lhs => rw [←actualFaceAmbientAxis_sum z,map_sum]
        unfold A
        rw [_root_.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,_root_.smul_apply]
        change z i*fderiv ℝ (actualFaceAxisWord actualFaceAmbientAxis I g) x (actualFaceAmbientAxis i)=W (i::I) x*z i
        rw [show W (i::I) x=fderiv ℝ (actualFaceAxisWord actualFaceAmbientAxis I g) x (actualFaceAmbientAxis i)
          by simp only [W,h0,ite_false,actualFaceAxisWord],mul_comm]
      have D := (dc.differentiableAt (by simp)).hasFDerivAt
      rw [t] at D
      exact D.congr_of_eventuallyEq K
  have all (n : ℕ) : ∀ I,ContDiffOn ℝ (n:WithTop ENat) (W I) U := by
    induction n with
    | zero =>
      intro I
      exact contDiffOn_zero.mpr (fun x hx=>(dw I x hx).continuousAt.continuousWithinAt)
    | succ n ih =>
      intro I
      rw [Nat.cast_succ]
      have H : ContDiffOn ℝ (n:WithTop ENat) (A I) U := by
        unfold A
        have b (i : Ix4) : ContDiffOn ℝ (n:WithTop ENat) (fun x=>W (i::I) x • dual i) U :=
          (ih (i::I)).smul contDiffOn_const
        have q : (fun x=>∑ i : Ix4,W (i::I) x • dual i)=
            (fun x=>W (0::I) x • dual 0+
              (W (1::I) x • dual 1+(W (2::I) x • dual 2+W (3::I) x • dual 3))) := by
          funext x
          rw [Fin.sum_univ_four]
          abel
        rw [q]
        exact (b 0).add ((b 1).add ((b 2).add (b 3)))
      have H' : ContDiffOn ℝ (n:WithTop ENat) (fderiv ℝ (W I)) U :=
        H.congr (fun x hx=>(dw I x hx).fderiv)
      exact (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).mpr
        ⟨fun x hx=>(dw I x hx).differentiableAt.differentiableWithinAt,by simp,H'⟩
  have sm : ContDiffOn ℝ ∞ (W []) U := by
    rw [contDiffOn_infty]
    exact fun n=>all n []
  apply sm.congr
  intro x hx
  by_cases h0 : actualGraphNormalRadius x=0
  · have f0 : f x=0 := flat x (ball_subset_closedBall hx) h0 []
    simp only [W,h0,ite_true,g,f0,mul_zero]
  · simp only [W,h0,ite_false,actualFaceAxisWord,g]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_general_flat_switch_smooth_on_axis_ball
