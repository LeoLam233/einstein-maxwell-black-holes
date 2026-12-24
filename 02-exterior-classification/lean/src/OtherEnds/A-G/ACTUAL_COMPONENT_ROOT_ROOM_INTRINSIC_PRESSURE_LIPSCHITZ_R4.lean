import TOD6_OTHER_END_ACTUAL_ROOT_ROOM_PAYS_INTRINSIC_PRESSURE_COMPARISON_R4
import TOD6_OTHER_END_ACTUAL_PROJECTED_GEOMETRY_FROM_SIGNED_ROOM_R7
open Set Filter Function Metric
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- On one actual local geometry room the intrinsic pressure of the
original labelled root is Lipschitz with the price paid by the two
center tangent derivatives. The pressure sees the same labelled root
throughout this room, not independent pressure functions on its sheets. -/
theorem OtherEndActualSignedCutRoom.actual_same_geometry_room_has_intrinsic_pressure_lipschitz
    {Q : OriginalKIDEndContext (M:=M) (S:=S)} {x : SpaceModel}
    {l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)}
    (D : OtherEndActualSignedCutRoom Q x l) (x₀ : Q.raw.outside)
    (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (e : SpaceModel) (s t : LabelPlane → ℝ)
    (δ τ B C V R₀ : ℝ) (hδ : 0 < δ) (hV : 0 ≤ V)
    (hC : V*(‖E.toContinuousLinearMap‖*max 1 B) < C)
    (hs0 : s 0 = 0) (ht0 : t 0 = 0) (hs : ContDiffAt ℝ 1 s 0) (ht : ContDiffAt ℝ 1 t 0)
    (hBs : ‖fderiv ℝ s 0‖ ≤ B) (hBt : ‖fderiv ℝ t 0‖ ≤ B)
    (hFe : 0 < fderiv ℝ D.f x e) (hGe : 0 < fderiv ℝ D.g x e)
    (U : SpaceModel → SpaceModel)
    (p : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → ℝ)
    (hp : ∀ u : SpaceModel, R₀ < ‖u‖ → Q.selectedEnd.R₀ < ‖u‖ →
      ∀ a : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      a.point = Q.selectedEnd.ι u → a.point ∉ Q.raw.outside →
      a ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} → ∃ d,
        OtherEndWrittenInwardPressureAt Q.selectedEnd.ι u d a.germ (fun z => (Q.endMetric z)⁻¹) U (p a))
    (L : LabelPlane → OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (hWhole : ∀ y ∈ ball 0 δ, ∀ u ∈ Ioo (-τ) τ,
      Q.selectedEnd.R₀ < ‖x+E (y,u)‖ ∧ R₀ < ‖x+E (y,u)‖)
    (hRoom : ∀ y ∈ ball 0 δ, s y ∈ Ioo (-τ) τ ∧ t y ∈ Ioo (-τ) τ ∧
      D.f (x+E (y,s y)) = 0 ∧ D.g (x+E (y,t y)) = 0 ∧
      StrictMonoOn (fun u => D.f (x+E (y,u))) (Ioo (-τ) τ) ∧
      StrictMonoOn (fun u => D.g (x+E (y,u))) (Ioo (-τ) τ) ∧
      (L y).point = Q.selectedEnd.ι (x+E (y,max (s y) (t y))) ∧
      (L y).germ = 𝓝[D.A] (L y).point ∧ (L y).point ∉ Q.raw.outside ∧
      L y ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point}) :
    let I := fun u => (Q.endMetric u)⁻¹
    ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.f U) x →
    ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.g U) x →
    (∀ w, fderiv ℝ D.f x w = 0 →
      |fderiv ℝ (otherEndWrittenInwardPairing I D.f U) x w| ≤ V*‖w‖) →
    (∀ w, fderiv ℝ D.g x w = 0 →
      |fderiv ℝ (otherEndWrittenInwardPairing I D.g U) x w| ≤ V*‖w‖) →
    ∃ r > 0, r ≤ δ ∧ ∀ y ∈ ball 0 r, ∀ z ∈ ball 0 r, dist (p (L y)) (p (L z)) ≤ C*dist y z := by
  intro I hU hV' hUF hUG
  apply other_end_actual_root_room_pays_intrinsic_pressure_comparison_from_its_center
    Q.selectedEnd.ι D.A E x e D.f D.g s t I U (p ∘ L)
      (-τ) τ δ B V C hδ hV hC hs0 ht0 hs ht hBs hBt
      (D.f_smooth.of_le (by simp)) (D.g_smooth.of_le (by simp)) hFe hGe D.signs
      hU hV' hUF hUG
  intro y hy R
  obtain ⟨hsy,hty,hFs,hGt,hMf,hMg,hL,hG,hOut,hCl⟩ := hRoom y hy
  have hTy : max (s y) (t y) ∈ Ioo (-τ) τ :=
    ⟨hsy.1.trans_le (le_max_left _ _),max_lt hsy.2 hty.2⟩
  obtain ⟨hFar,hR⟩ := hWhole y hy (max (s y) (t y)) hTy
  have hJ : ContinuousAt Q.selectedEnd.ι R :=
    (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hFar)).continuousAt
  obtain ⟨d,hP⟩ := hp R hR hFar (L y) hL hOut hCl
  rw [hG,hL] at hP
  exact ⟨hsy,hty,hFs,hGt,hMf,hMg,hJ,d,hP⟩

end
end EMClassification
#print axioms EMClassification.OtherEndActualSignedCutRoom.actual_same_geometry_room_has_intrinsic_pressure_lipschitz
