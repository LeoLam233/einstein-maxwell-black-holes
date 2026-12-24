import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_ONE_SIDE_JET_BOX
import TOD6_HORIZON_ACTUAL_CORNER_SAME_LIP_AND_TIME_SMOOTH_ON_COMMON_BALL_R2
import TOD6_HORIZON_ACTUAL_CORNER_VERTICAL_ACTUAL_AXIS_DERIVATIVE

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

omit [MeasurableSpace M] [BorelSpace M] in theorem same_box_lip_and_time_on_common_ball (D : H.OriginalOneSideCornerJetBox p) :
    ∃ r > (0:ℝ), ContDiffOn ℝ ∞ D.lip (ball (0:SpaceModel) r) ∧
    ContDiffOn ℝ ∞ (fun y => D.bPlus (D.lip y • D.axis+y)) (ball (0:SpaceModel) r) := by
  let axis := D.axis
  let a := D.lip
  let P := D.bPlus
  let Q := D.bMinus
  let A := originalCornerVerticalAffine axis
  let f := P ∘ A
  let g := Q ∘ A
  let u := fun y : SpaceModel => P (a y • axis+y)
  let O := D.room
  let pj := D.jp
  let qj := D.jq
  let v := D.v
  let top := D.top
  let κ := D.κ
  have hL : LipschitzOnWith D.K a (closedBall 0 v) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro y hy w hw
    simpa only [dist_eq_norm,Real.norm_eq_abs] using D.lipBound y hy w hw
  have hDom (y : SpaceModel) (hy : y ∈ closedBall (0:SpaceModel) v)
      (t : ℝ) (ht : t ∈ Ioo (-top) top) (hta : a y < t) :
      t • axis+y ∈ ball (0:SpaceModel) D.R ∧ 0 < (P-Q) (t • axis+y) :=
    ⟨(D.actualMargin y hy t ht hta).1,(((D.sameSide y hy).2.2 t ht).mpr hta).1⟩
  have hFull (x : SpaceModel) (hx : x ∈ ball (0:SpaceModel) D.R) (hx0 : 0 < (P-Q) x)
      (b : SpaceModel → ℝ) (hb : b ∈ ({P,Q}:Set (SpaceModel → ℝ))) :
      ContDiffAt ℝ (1+1) b x ∧ ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ D.hCost ∧
        fderiv ℝ (fderiv ℝ b) x = D.J (x,b x,fderiv ℝ b x) := by
    obtain ⟨hpc,hqc,hpb,hqb,hj⟩ := D.physicalJet x hx hx0
    rcases (show b=P ∨ b=Q from by simpa only [mem_insert_iff,mem_singleton_iff] using hb) with h|h
    · rw [h]; exact ⟨hpc.of_le (by simp),hpb,hj P (by simp [P])⟩
    · rw [h]; exact ⟨hqc.of_le (by simp),hqb,hj Q (by simp [Q])⟩
  obtain ⟨B,hB,hBC⟩ := original_corner_true_vertical_extension_rhs axis D.J D.rhs_smooth
  have hTr (y : SpaceModel) (hy : y ∈ closedBall (0:SpaceModel) v) :
      a y < top ∧ f (y,a y) = u y ∧ g (y,a y) = u y := by
    have he : P (a y • axis+y) = Q (a y • axis+y) := sub_eq_zero.mp (D.sameSide y hy).2.1
    have hA : A (y,a y) = a y • axis+y := original_corner_vertical_affine_reads_actual_point axis y (a y)
    exact ⟨(D.sameSide y hy).1.2,by change P (A (y,a y)) = u y; rw [hA],
      by change Q (A (y,a y)) = u y; rw [hA]; exact he.symm⟩
  have hSm : ∃ r > (0:ℝ), ContDiffOn ℝ ∞ a (ball (0:SpaceModel) r) ∧ ContDiffOn ℝ ∞ u (ball (0:SpaceModel) r) := by
    refine horizon_corner_actual_same_lip_and_time_smooth_on_common_ball a u v top D.v_pos D.top_pos D.lip0 D.K hL
      O D.room_open D.room0 pj qj D.jp_smooth D.jq_smooth f g (D.bpLip.continuous.comp A.continuous) (D.bqLip.continuous.comp A.continuous)
      hTr B B hB.continuous hB.continuous κ D.gap_pos ?_
    intro x hx
    obtain ⟨hxS,hxLo,hxHi⟩ := (show x.1 ∈ closedBall (0:SpaceModel) v ∧ a x.1 < x.2 ∧ x.2 < top from hx.2)
    have hXt : x.2 ∈ Ioo (-top) top := ⟨(D.sameSide x.1 hxS).1.1.trans hxLo,hxHi⟩
    obtain ⟨hxR,hxG⟩ := hDom x.1 hxS x.2 hXt hxLo
    have hAx : A x = x.2 • axis+x.1 := original_corner_vertical_affine_reads_actual_point axis x.1 x.2
    have hpR := hFull (A x) (hAx.symm ▸ hxR) (hAx.symm ▸ hxG) P (by simp)
    have hqR := hFull (A x) (hAx.symm ▸ hxR) (hAx.symm ▸ hxG) Q (by simp)
    have dp : ContDiffAt ℝ (1+1) f x := hpR.1.comp x A.contDiff.contDiffAt
    have dq : ContDiffAt ℝ (1+1) g x := hqR.1.comp x A.contDiff.contDiffAt
    have hP' : DifferentiableAt ℝ P (A x) := hpR.1.differentiableAt (by simp)
    have hQ' : DifferentiableAt ℝ Q (A x) := hqR.1.differentiableAt (by simp)
    refine ⟨(D.exactJets x hx).1,(D.exactJets x hx).2,
      ⟨dp.differentiableAt (by simp),dp.fderiv_right_succ.differentiableAt (by simp)⟩,
      ⟨dq.differentiableAt (by simp),dq.fderiv_right_succ.differentiableAt (by simp)⟩,
      hBC P x hpR.1 hpR.2.2,hBC Q x hqR.1 hqR.2.2,?_⟩
    change κ ≤ fderiv ℝ (P ∘ A) x (0,1)-fderiv ℝ (Q ∘ A) x (0,1)
    rw [original_corner_vertical_actual_axis_derivative axis P x hP',
      original_corner_vertical_actual_axis_derivative axis Q x hQ']
    have hD : fderiv ℝ (P-Q) (A x) = fderiv ℝ P (A x)-fderiv ℝ Q (A x) :=
      (hP'.hasFDerivAt.sub hQ'.hasFDerivAt).fderiv
    rw [←sub_apply,←hD,hAx]
    exact (D.actualMargin x.1 hxS x.2 hXt hxLo).2
  exact hSm

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_lip_and_time_on_common_ball
