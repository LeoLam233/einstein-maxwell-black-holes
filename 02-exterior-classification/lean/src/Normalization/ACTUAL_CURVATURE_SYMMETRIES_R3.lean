import TOD2_NORM_KILLING_COMM_R4
import Mathlib.Tactic.Linarith

/-! The Lorentz curvature symmetries of the same actual connection.
They follow from the actual metric's second derivative and torsion,
and supply the reductions of the mixed/two-normal initial-end slots. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option maxRecDepth 4650
set_option maxHeartbeats 3900000
local notation "E" => SpaceTimeModel

def normLowerCurvature (G : Cov2) (x A B C D : E) : ℝ :=
  chartB G x (normChartCurvature G x A B C) D

theorem norm_actual_curvature_antisymm_first (G : Cov2) (x A B C D : E) :
    normLowerCurvature G x A B C D = -normLowerCurvature G x B A C D := by
  unfold normLowerCurvature normChartCurvature
  simp only [map_add,map_sub,add_apply,sub_apply]
  ring

theorem norm_actual_dGamma_torsion {G : Cov2} {x : E}
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (a b c : E) : fderiv ℝ (chartGamma G) x a b c=fderiv ℝ (chartGamma G) x a c b := by
  have ev : (fun y=>chartGamma G y b c)=ᶠ[𝓝 x](fun y=>chartGamma G y c b) :=
    near.mono (fun _ h=>h.torsion b c)
  have H (v w : E) : fderiv ℝ (fun y=>chartGamma G y v w) x a=
      fderiv ℝ (chartGamma G) x a v w := by
    have j := ((norm_chart_line_differentiates (chartGamma G) a M.Γ).clm_apply
      (hasDerivAt_const (0:ℝ) v)).clm_apply (hasDerivAt_const (0:ℝ) w)
    simp only [map_zero,add_zero] at j
    exact (norm_chart_line_differentiates (fun y=>chartGamma G y v w) a
      ((M.Γ.clm_apply (differentiableAt_const v)).clm_apply
        (differentiableAt_const w))).unique j
  rw [←H b c,←H c b,ev.fderiv_eq]

theorem norm_actual_curvature_antisymm_last {G : Cov2} {x : E}
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (A B C D : E) :
    normLowerCurvature G x A B C D = -normLowerCurvature G x A B D C := by
  have X := M.second_slot near A B C D
  have Y := M.second_slot near B A C D
  have h : ContDiffAt ℝ (1+1) (fun y=>chartB G y C D) x :=
    (M.B.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  rw [h.isSymmSndFDerivAt (by simp;decide) A B,Y] at X
  rw [M.torsion C B,M.torsion D B,M.torsion C A,M.torsion D A,
    norm_actual_dGamma_torsion M near A C B,norm_actual_dGamma_torsion M near A D B,
    norm_actual_dGamma_torsion M near B C A,norm_actual_dGamma_torsion M near B D A] at X
  unfold normLowerCurvature normChartCurvature
  simp only [map_add,map_sub,add_apply,sub_apply] at X ⊢
  rw [M.symm (fderiv ℝ (chartGamma G) x A B D) C,
      M.symm (fderiv ℝ (chartGamma G) x B A D) C,
      M.symm (chartGamma G x A (chartGamma G x B D)) C,
      M.symm (chartGamma G x B (chartGamma G x A D)) C]
  linarith only [X]

theorem norm_actual_curvature_Bianchi {G : Cov2} {x : E}
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (A B C D : E) :
    normLowerCurvature G x A B C D+normLowerCurvature G x B C A D+
      normLowerCurvature G x C A B D=0 := by
  have Q := norm_actual_dGamma_torsion M near
  unfold normLowerCurvature normChartCurvature
  rw [←Q A B C,Q B A C,←Q C A B,M.torsion C B,M.torsion A C,M.torsion A B]
  simp only [map_add,map_sub,add_apply,sub_apply]
  ring

theorem norm_actual_curvature_exchange_pairs {G : Cov2} {x : E}
    (M : MetricConnectionAt G x) (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (A B C D : E) :
    normLowerCurvature G x A B C D=normLowerCurvature G x C D A B := by
  have F := norm_actual_curvature_antisymm_first G x
  have L := norm_actual_curvature_antisymm_last M near
  have Q := norm_actual_curvature_Bianchi M near
  have q₁ := Q A B C D
  have q₂ := Q A B D C
  have q₃ := Q A C D B
  have q₄ := Q B C D A
  rw [F C A B D] at q₁
  rw [L A B D C,F D A B C] at q₂
  rw [L A C D B,F D A C B,L A D C B,neg_neg] at q₃
  rw [L B C D A,L C D B A,F D B C A,L B D C A,neg_neg] at q₄
  linarith only [q₁,q₂,q₃,q₄]

end
end EMClassification
#print axioms EMClassification.norm_actual_curvature_antisymm_last
#print axioms EMClassification.norm_actual_curvature_Bianchi
#print axioms EMClassification.norm_actual_curvature_exchange_pairs

