import TOD6_HORIZON_GENERATOR_ACTUAL_INITIAL_NORMALIZED_SCREEN_FRAME_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.original_actual_initial_screen_frame_exists
    (H : ClassificationInput (M:=M) (S:=S)) (x : M) (k : TVec x)
    (lam : TVec x →L[ℝ] ℝ) (hk : H.g x k k = 0) (hLam : lam k = 1) :
    ∃ e : Fin 2 → TVec x, (∀ i, lam (e i) = 0 ∧ H.g x k (e i) = 0) ∧
      ∀ i j, H.g x (e i) (e j) = if i=j then 1 else 0 := by
  obtain ⟨J,hJ⟩ := H.lorentz x
  obtain ⟨X,Y,h⟩ := horizon_lightScreen_from_written_Lorentz_frame (H.g x) J hJ k
  exact horizon_lightScreen_normalized_covector_initial_frame (H.g x) k X Y h
    (actualMetric_symmetry H.g H.lorentz x) hk lam hLam

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_actual_initial_screen_frame_exists