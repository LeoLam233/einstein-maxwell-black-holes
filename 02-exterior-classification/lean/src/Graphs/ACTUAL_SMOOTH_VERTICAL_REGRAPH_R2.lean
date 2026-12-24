import TOD4_GRAPH_ACTUAL_VERTICAL_STRIP_CONE_DERIVATIVE
import TOD2_WEDGE_ORIGINAL_EDGE_SMOOTH_IMPLICIT_GAP_R2

/-! The common tilted box contains a smooth patch of precisely
the original graph. Smooth inversion is needed only after the
true common-radius root and its uniqueness are established. -/
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1750000 in
theorem actualGraph_same_vertical_smooth_root_of_written_future_cone
    (F : ℝ×E→ℝ) (x₀ : E) (t₀ R B : ℝ) (L : NNReal)
    (hR : 0<R) (hB : 0<B) (fit : 3*(L:ℝ)*R<B) (anchor : F (t₀,x₀)=0)
    (H : ∀ q∈Icc (t₀-B) (t₀+B) ×ˢ ball x₀ R,ContDiffAt ℝ ∞ F q)
    (V : ∀ q∈Icc (t₀-B) (t₀+B) ×ˢ ball x₀ R,0<fderiv ℝ F q (1,0))
    (C : ∀ q∈Icc (t₀-B) (t₀+B) ×ˢ ball x₀ R,∀ w : E,
      0≤fderiv ℝ F q ((L:ℝ)*‖w‖,w)) :
    ∃ u : E→ℝ,ContDiffOn ℝ ∞ u (ball x₀ R) ∧
      LipschitzOnWith L u (ball x₀ R) ∧ u x₀=t₀ ∧
      (∀ x∈ball x₀ R,F (u x,x)=0 ∧ |u x-t₀|≤(L:ℝ)*dist x x₀) ∧
      ∀ x∈ball x₀ R,∀ t∈Icc (t₀-B) (t₀+B),F (t,x)=0→t=u x := by
  let S := ball x₀ R
  let J := Icc (t₀-B) (t₀+B)
  obtain ⟨u,Lu,H₀,uZ,uniq⟩ := actualGraph_vertical_strip_from_same_written_cone F x₀ t₀ R B L
    hR hB fit anchor (fun q qU=>(H q qU).differentiableAt (by simp)) V C
  let swap : (E×ℝ)→L[ℝ](ℝ×E) :=
    (ContinuousLinearMap.snd ℝ E ℝ).prod (ContinuousLinearMap.fst ℝ E ℝ)
  let f := F∘swap
  have uu (y : E) (Y : y∈S) : (u y,y)∈J×ˢ S := by
    have r := mul_le_mul_of_nonneg_left (mem_ball.mp Y).le L.coe_nonneg
    have e := abs_le.mp (uZ y Y).2
    have h := mul_nonneg L.coe_nonneg hR.le
    exact ⟨⟨by linarith only [r,e.1,h,fit],by linarith only [r,e.2,h,fit]⟩,Y⟩
  have fC (y : E) (Y : y∈S) : ContDiffAt ℝ ∞ f (y,u y) :=
    (H (u y,y) (uu y Y)).comp (y,u y) swap.contDiff.contDiffAt
  have fV (y : E) (Y : y∈S) : fderiv ℝ f (y,u y) (0,1)≠0 := by
    have DF := (H (u y,y) (uu y Y)).differentiableAt (by simp)
    have K := DF.hasFDerivAt.comp (y,u y) swap.hasFDerivAt
    change fderiv ℝ (F∘swap) (y,u y) (0,1)≠0
    rw [K.fderiv]
    exact (V (u y,y) (uu y Y)).ne'
  have uC := EMClassification.WedgeEdge.original_wedge_selected_edge_is_smooth_on_actual_strip
    f u S isOpen_ball fC Lu.continuousOn (fun y Y=>(uZ y Y).1) fV
  exact ⟨u,uC,Lu,H₀,uZ,uniq⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_vertical_smooth_root_of_written_future_cone