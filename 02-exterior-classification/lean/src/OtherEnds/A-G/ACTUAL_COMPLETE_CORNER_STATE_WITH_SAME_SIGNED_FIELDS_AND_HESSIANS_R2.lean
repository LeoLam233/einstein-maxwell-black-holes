import TOD6_OTHER_END_ACTUAL_ORIGINAL_COMPONENT_CORNER_STATE_EXISTS
import TOD6_OTHER_END_ACTUAL_FAR_PERSISTENT_CORNER_SIGNED_HESSIAN_WITH_ROWS_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- One original cut corner, with the persistent marked side and the
two actual cut fields furnishing both its four KID rows and its two Hessians. -/
structure OtherEndOriginalCornerSheetRoom (Q : OriginalKIDEndContext (M:=M) (S:=S))
    (x₀ : Q.raw.outside) (s : ℝ) where
  c : OtherEndOriginalComponentCornerState Q x₀ s
  W : Set M
  A : Set M
  f : SpaceModel → ℝ
  g : SpaceModel → ℝ
  κ : ℝ
  μ : ℝ
  W_open : IsOpen W
  here : Q.selectedEnd.ι c.x ∈ W
  A_open : IsOpen A
  closureA : Q.selectedEnd.ι c.x ∈ closure A
  inside : A ⊆ Q.raw.outside
  germ : c.l.germ = 𝓝[A] (Q.selectedEnd.ι c.x)
  persist : ∀ p ∈ W, A ∈ originalExteriorSideLabels Q.raw.outside p
  signs : ∀ᶠ y in 𝓝 c.x, Q.selectedEnd.ι y ∈ A ↔ 0 < f y ∧ 0 < g y
  f0 : f c.x = 0
  g0 : g c.x = 0
  f_smooth : ContDiffAt ℝ ∞ f c.x
  g_smooth : ContDiffAt ℝ ∞ g c.x
  κ_pos : 0 < κ
  μ_pos : 0 < μ
  f_row : ∀ u, fderiv ℝ f c.x u = κ*
    Q.raw.otherEndActualCutBilinear Q.selectedEnd c.x (-c.v) u
  g_row : ∀ u, fderiv ℝ g c.x u = μ*
    Q.raw.otherEndActualCutBilinear Q.selectedEnd c.x c.w u
  f_Hessian : ∀ u v : SpaceModel, fderiv ℝ f c.x u = 0 → fderiv ℝ f c.x v = 0 →
    fderiv ℝ (fderiv ℝ f) c.x u v - fderiv ℝ f c.x (normCutIntrinsicGamma Q.endMetric c.x u v) =
      endMatrixPair (Q.endSecond c.x) u v * κ
  g_Hessian : ∀ u v : SpaceModel, fderiv ℝ g c.x u = 0 → fderiv ℝ g c.x v = 0 →
    fderiv ℝ (fderiv ℝ g) c.x u v - fderiv ℝ g c.x (normCutIntrinsicGamma Q.endMetric c.x u v) =
      endMatrixPair (Q.endSecond c.x) u v * (-μ)

/-- Every remote actual corner label of S₀ supplies this simultaneous
room. The two fields and both normalized directions are chosen only once. -/
theorem OriginalKIDEndContext.other_end_actual_chosen_component_corner_has_one_signed_sheet_and_eigenrow_room
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (hs : s=1 ∨ s= -1) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ → ∀ x₀ : Q.raw.outside,
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ p ∈ Q.raw.cutComponent x₀, p.val=k.point} →
      l.point ∈ Q.raw.HplusClosed → l.point ∈ Q.raw.HminusClosed →
      ∃ B : OtherEndOriginalCornerSheetRoom Q x₀ s, B.c.x=x ∧ B.c.l=l := by
  obtain ⟨R,hR⟩ := Q.other_end_actual_persistent_far_corner_cut_signs_physical_Hessian_and_all_rows s hs
  obtain ⟨c,hc,hC⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  refine ⟨max R c,hc.trans (le_max_right _ _),?_⟩
  intro x hx x₀ l he ho hCl hP hM
  obtain ⟨W,A,f,g,v,w,d,t,a,b,hW,hHere,hA,hClose,hInside,hSide,hPers,
    hf0,hg0,hf,hg,hSign,hd,ht,hvw,hF,hG,hv,hw,hHf,hHg,h1,h2,h3,h4,hT,hT'⟩ :=
    hR x ((le_max_left R c).trans_lt hx) l he hP hM
  obtain ⟨hB,hDet,hSym,hMet⟩ := hC x ((le_max_right R c).trans_lt hx)
  let p := Q.selectedEnd.ι x
  let J := mfderiv CutModel STModel Q.selectedEnd.ι x
  have hMetr (u z : SpaceModel) : endMatrixPair (Q.endMetric x) u z = Q.raw.g p (J u) (J z) :=
    (hMet u z).trans (Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x u z)
  have hw' := (hMetr w w).trans hw
  have hFv : fderiv ℝ f x ≠ 0 := by
    intro h
    have hN := hF v
    have hj : J (-v) = -J v := map_neg (mfderiv CutModel STModel Q.selectedEnd.ι x) v
    change fderiv ℝ f x v = d*Q.raw.g p (J (-v)) (J v) at hN
    rw [h,_root_.zero_apply,hj,map_neg,neg_apply,hv] at hN
    linarith
  have hGW (u : SpaceModel) : fderiv ℝ g x u = t*endMatrixPair (Q.endMetric x) u w := by
    rw [hG,hMetr,actualMetric_symmetry Q.raw.g Q.raw.lorentz]
  have hReal : OtherEndExactWrittenSideUnitNormalAt Q.selectedEnd.ι x l.germ (Q.endMetric x) w :=
    ⟨A,g,f,t,hSide.symm,hSign.mono (fun _ hy => hy.trans and_comm),hg0,hf0,
      hg.differentiableAt (by simp),hf.differentiableAt (by simp),hFv,ht,hw',hGW⟩
  obtain ⟨hBase,hDual⟩ := Q.other_end_actual_both_corner_eigenvalues_match_signed_same_normal_pairings
    x s a b v w hB hDet hSym h1 h2 h3 h4
  have hDat : Q.OtherEndGenuineCornerPairAt s x l v w := by
    refine ⟨hv,hw,hvw,hReal,?_,?_,?_,?_,hT,hT'⟩
    · rw [hBase,neg_neg]; exact h1
    · rw [hBase]; exact h2
    · rw [hDual,neg_neg]; exact h3
    · rw [hDual]; exact h4
  let C : OtherEndOriginalComponentCornerState Q x₀ s := ⟨x,l,v,w,he,ho,hCl,hP,hM,hDat⟩
  have hBilin (u v : SpaceModel) := Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric
    Q.selectedEnd x u v
  have hDf (u : SpaceModel) : fderiv ℝ f x u = d*Q.raw.otherEndActualCutBilinear Q.selectedEnd x (-v) u := by
    rw [hBilin]; exact hF u
  have hDg (u : SpaceModel) : fderiv ℝ g x u = t*Q.raw.otherEndActualCutBilinear Q.selectedEnd x w u := by
    rw [hBilin]; exact hG u
  exact ⟨⟨C,W,A,f,g,d,t,hW,hHere,hA,hClose,hInside,hSide,hPers,hSign,
    hf0,hg0,hf,hg,hd,ht,hDf,hDg,hHf,hHg⟩,rfl,rfl⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_chosen_component_corner_has_one_signed_sheet_and_eigenrow_room
