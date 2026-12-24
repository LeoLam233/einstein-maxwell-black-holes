import TOD2_NORM_PHYSICAL_FRAME_TRACE_R5

/-! C30R §2: reconstruct all actual spacetime curvature slots
from Gauss, Codazzi, and the Ricci contraction in that same frame. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped BigOperators ContDiff Topology Manifold Matrix
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3700

theorem norm_complete_frame_curvature_budget
    (R : Ix4→Ix4→Ix4→Ix4→ℝ) (Ric : Ix4→Ix4→ℝ) (S C B : ℝ)
    (hS : 0≤S) (hC : 0≤C) (hB : 0≤B)
    (swap₁ : ∀a b c d,R a b c d= -R b a c d)
    (swap₂ : ∀a b c d,R a b c d= -R a b d c)
    (pair : ∀a b c d,R a b c d=R c d a b)
    (sp : ∀i j k l : Ix3, |R i.succ j.succ k.succ l.succ|≤S)
    (mix : ∀i j k : Ix3,|R i.succ j.succ 0 k.succ|≤C)
    (rr : ∀i j : Ix3,Ric i.succ j.succ= -R 0 j.succ 0 i.succ+
      ∑ k:Ix3,R k.succ j.succ k.succ i.succ)
    (rb : ∀i j : Ix3,|Ric i.succ j.succ|≤B) :
    ∀a b c d,|R a b c d|≤B+4*S+C := by
  have z₁ (c d : Ix4) : R 0 0 c d=0 := by linarith only [swap₁ 0 0 c d]
  have z₂ (a b : Ix4) : R a b 0 0=0 := by linarith only [swap₂ a b 0 0]
  have commonS : S≤B+4*S+C := by linarith only [hS,hC,hB]
  have commonC : C≤B+4*S+C := by linarith only [hS,hB]
  have commonZ : 0≤B+4*S+C := by linarith only [hS,hC,hB]
  have one (i j k : Ix3) : |R 0 i.succ j.succ k.succ|≤B+4*S+C := by
    rw [pair]
    exact (mix j k i).trans commonC
  have two (i j : Ix3) : |R 0 i.succ 0 j.succ|≤B+4*S+C := by
    let A := ∑ k:Ix3,R k.succ i.succ k.succ j.succ
    have eq : R 0 i.succ 0 j.succ=A-Ric j.succ i.succ := by
      dsimp [A]
      linarith only [rr j i]
    rw [eq]
    have v : |A|≤3*S := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact (Finset.sum_le_sum (fun k _=>sp k i k j)).trans (by norm_num)
    exact (abs_sub _ _).trans (by linarith only [v, rb j i,hS,hC])
  intro a b c d
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    induction c using Fin.cases <;> induction d using Fin.cases
  all_goals first
    | rw [z₁,abs_zero]; exact commonZ
    | rw [z₂,abs_zero]; exact commonZ
    | exact (sp _ _ _ _).trans commonS
    | exact (mix _ _ _).trans commonC
    | exact two _ _
    | exact one _ _ _
    | rw [swap₂ _ _ _ 0,abs_neg]; exact two _ _
    | rw [swap₂ _ _ _ 0,abs_neg]; exact (mix _ _ _).trans commonC
    | rw [swap₁ _ 0 _ _,abs_neg]; exact one _ _ _
    | rw [swap₁ _ 0 _ _,abs_neg]; exact two _ _
    | rw [swap₁ _ 0 _ _,abs_neg,swap₂ _ _ _ 0,abs_neg]; exact two _ _

theorem norm_original_all_curvature_from_actual_spatial_normal_slots
    {G : Cov2} {x : SpaceTimeModel} (M : MetricConnectionAt G x)
    (near : ∀ᶠ y in 𝓝 x,MetricConnectionAt G y)
    (e : Ix4→SpaceTimeModel)
    (ortho : ∀a b,chartB G x (e a) (e b)=normDFrame a b)
    (S C B : ℝ) (hS : 0≤S) (hC : 0≤C) (hB : 0≤B)
    (sp : ∀i j k l : Ix3,|normLowerCurvature G x (e i.succ) (e j.succ) (e l.succ) (e k.succ)|≤S)
    (mix : ∀i j k : Ix3,|normLowerCurvature G x (e i.succ) (e j.succ) (e k.succ) (e 0)|≤C)
    (rb : ∀i j : Ix3,|normFramePullMat (normFrameRows e) (Matrix.of (ricci G x)) i.succ j.succ|≤B) :
    ∀a b c d,|normLowerCurvature G x (e a) (e b) (e d) (e c)|≤B+4*S+C := by
  let R (a b c d : Ix4) := normLowerCurvature G x (e a) (e b) (e d) (e c)
  let Ric := normFramePullMat (normFrameRows e) (Matrix.of (ricci G x))
  have first (a b c d : Ix4) : R a b c d= -R b a c d := by
    exact norm_actual_curvature_antisymm_first G x _ _ _ _
  have second (a b c d : Ix4) : R a b c d= -R a b d c := by
    unfold R
    exact norm_actual_curvature_antisymm_last M near _ _ _ _
  have pairs (a b c d : Ix4) : R a b c d=R c d a b := by
    unfold R
    rw [norm_actual_curvature_exchange_pairs M near (e a) (e b) (e d) (e c),
      norm_actual_curvature_antisymm_first G x (e d) (e c) (e a) (e b),
      norm_actual_curvature_antisymm_last M near (e c) (e d) (e a) (e b),neg_neg]
  have rc (i j : Ix3) : Ric i.succ j.succ= -R 0 j.succ 0 i.succ+
      ∑ k:Ix3,R k.succ j.succ k.succ i.succ := by
    dsimp [Ric]
    rw [norm_actual_frame_ricci_trace M near e ortho, Fin.sum_univ_succ]
    simp [R,normFrameSign,Fin.succ_ne_zero]
  exact norm_complete_frame_curvature_budget R Ric S C B hS hC hB first second pairs sp mix rc rb

end
end EMClassification
#print axioms EMClassification.norm_complete_frame_curvature_budget
#print axioms EMClassification.norm_original_all_curvature_from_actual_spatial_normal_slots
