import TOD6_OTHER_END_ACTUAL_SAME_LABEL_PROJECTED_PRESSURE_LOCAL_LIPSCHITZ_R2
import TOD6_OTHER_END_ACTUAL_AXIS_AND_SIDE_PERSIST_AT_CLOSE_ROOTS_R4
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Narrow realization of the common pressure comparison on the
actual projected root. All nearby witness fields are evaluated at
the same physical root and kept within the original sign germ. -/
theorem other_end_actual_root_room_pays_intrinsic_pressure_comparison_from_its_center
    {M : Type*} [TopologicalSpace M]
    (j : SpaceModel → M) (A : Set M) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel)
    (x e : SpaceModel) (f g : SpaceModel → ℝ) (s t : LabelPlane → ℝ)
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel) (P : LabelPlane → ℝ)
    (l h δ B V C : ℝ) (hδ : 0 < δ) (hV : 0 ≤ V) (hC : V*(‖E.toContinuousLinearMap‖*max 1 B) < C)
    (hs0 : s 0 = 0) (ht0 : t 0 = 0) (hs : ContDiffAt ℝ 1 s 0) (ht : ContDiffAt ℝ 1 t 0)
    (hBs : ‖fderiv ℝ s 0‖ ≤ B) (hBt : ‖fderiv ℝ t 0‖ ≤ B)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (heF : 0 < fderiv ℝ f x e) (heG : 0 < fderiv ℝ g x e)
    (hSign : ∀ᶠ y in 𝓝 x, j y ∈ A ↔ 0 < f y ∧ 0 < g y)
    (hU : ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I f U) x)
    (hU' : ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I g U) x)
    (hDf : ∀ w, fderiv ℝ f x w = 0 →
      |fderiv ℝ (otherEndWrittenInwardPairing I f U) x w| ≤ V*‖w‖)
    (hDg : ∀ w, fderiv ℝ g x w = 0 →
      |fderiv ℝ (otherEndWrittenInwardPairing I g U) x w| ≤ V*‖w‖)
    (hRoom : ∀ y ∈ ball 0 δ,
      let R := x+E (y,max (s y) (t y))
      s y ∈ Ioo l h ∧ t y ∈ Ioo l h ∧
      f (x+E (y,s y)) = 0 ∧ g (x+E (y,t y)) = 0 ∧
      StrictMonoOn (fun z => f (x+E (y,z))) (Ioo l h) ∧
      StrictMonoOn (fun z => g (x+E (y,z))) (Ioo l h) ∧
      ContinuousAt j R ∧ ∃ d, OtherEndWrittenInwardPressureAt j R d (𝓝[A] (j R)) I U (P y)) :
    ∃ r > 0, r ≤ δ ∧ ∀ y ∈ ball 0 r, ∀ z ∈ ball 0 r, dist (P y) (P z) ≤ C*dist y z := by
  let F := fun y : LabelPlane => x+E (y,s y)
  let G := fun y : LabelPlane => x+E (y,t y)
  have hF0 : F 0 = x := by simp [F,hs0,←Prod.zero_eq_mk]
  have hG0 : G 0 = x := by simp [G,ht0,←Prod.zero_eq_mk]
  have hNs := other_end_actual_same_positive_axis_and_signed_side_persist_at_close_roots
    j A E x e f g s t hs0 ht0 hs.continuousAt ht.continuousAt hf hg heF heG hSign
  have hB : ∀ᶠ y in 𝓝 (0:LabelPlane), y ∈ ball 0 δ := ball_mem_nhds _ hδ
  have hFs : (f ∘ F) =ᶠ[𝓝 (0:LabelPlane)] (fun _ => (0:ℝ)) :=
    hB.mono (fun y hy => (hRoom y hy).2.2.1)
  have hGs : (g ∘ G) =ᶠ[𝓝 (0:LabelPlane)] (fun _ => (0:ℝ)) :=
    hB.mono (fun y hy => (hRoom y hy).2.2.2.1)
  obtain ⟨r,hr,hR⟩ := other_end_actual_same_labelled_projected_pressure_local_lipschitz
    j A E x 0 e s t I U f g P l h B V C hV hC hs ht hBs hBt
    (by change DifferentiableAt ℝ f (F 0); rw [hF0]; exact hf.differentiableAt (by simp))
    (by change DifferentiableAt ℝ g (G 0); rw [hG0]; exact hg.differentiableAt (by simp))
    (by change ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I f U) (F 0); rw [hF0]; exact hU)
    (by change ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I g U) (G 0); rw [hG0]; exact hU') hFs hGs
    (by change ∀ w, fderiv ℝ f (F 0) w = 0 → |fderiv ℝ (otherEndWrittenInwardPairing I f U) (F 0) w| ≤ V*‖w‖; rw [hF0]; exact hDf)
    (by change ∀ w, fderiv ℝ g (G 0) w = 0 → |fderiv ℝ (otherEndWrittenInwardPairing I g U) (G 0) w| ≤ V*‖w‖; rw [hG0]; exact hDg)
    (by
      filter_upwards [hB,hNs] with y hy hN
      obtain ⟨hsy,hty,hfy,hgy,hMf,hMg,hj,hw⟩ := hRoom y hy
      exact ⟨hsy,hty,hfy,hgy,hMf,hMg,hj,hw,hN.2.2.2.2,hN.1,hN.2.1,hN.2.2.1,hN.2.2.2.1⟩)
  exact ⟨min r δ,lt_min hr hδ,min_le_right _ _,
    fun y hy z hz => hR y (ball_subset_ball (min_le_left _ _) hy) z (ball_subset_ball (min_le_left _ _) hz)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_root_room_pays_intrinsic_pressure_comparison_from_its_center
