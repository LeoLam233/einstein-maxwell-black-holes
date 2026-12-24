import TOD6_OTHER_END_ACTUAL_ORDINARY_PERSISTENT_ON_CLOSED_WINDOW_R3
import TOD6_OTHER_END_ACTUAL_ORDINARY_POSITIVE_OWN_NATIVE_SCALE_R2
import TOD6_OTHER_END_ACTUAL_CORNER_POSITIVE_OWN_NATIVE_SCALES_R3
import TOD6_OTHER_END_ACTUAL_PERSISTENT_ONE_BRANCH_DETECTS_WINDOW
open Set Filter Function
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- The same original label, same nearby side, and the two actual
written fields in one packet. Ordinary rooms repeat their one
constraint. All derivatives are of those exact fields. -/
structure OtherEndActualSignedCutRoom (Q : OriginalKIDEndContext (M:=M) (S:=S))
    (x : SpaceModel) (l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) where
  W : Set M
  A : Set M
  f : SpaceModel → ℝ
  g : SpaceModel → ℝ
  v : SpaceModel
  w : SpaceModel
  c : ℝ
  d : ℝ
  n : ℝ
  m : ℝ
  W_open : IsOpen W
  here : l.point ∈ W
  A_open : IsOpen A
  A_inside : A ⊆ Q.raw.outside
  germ : l.germ = 𝓝[A] (Q.selectedEnd.ι x)
  persist : ∀ p ∈ closure A ∩ W, A ∈ originalExteriorSideLabels Q.raw.outside p
  detect : ∀ q ∈ (OriginalExteriorSideGerm.sideWindow (sheets:=originalExteriorSideLabels Q.raw.outside) W A :
    Set (OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))),
    q.point ∈ closure A ∧ q.germ = 𝓝[A] q.point
  signs : ∀ᶠ y in 𝓝 x, Q.selectedEnd.ι y ∈ A ↔ 0 < f y ∧ 0 < g y
  f0 : f x = 0
  g0 : g x = 0
  f_smooth : ContDiffAt ℝ ∞ f x
  g_smooth : ContDiffAt ℝ ∞ g x
  c_pos : 0 < c
  d_pos : 0 < d
  v_unit : endMatrixPair (Q.endMetric x) v v = 1
  w_unit : endMatrixPair (Q.endMetric x) w w = 1
  f_row : ∀ u, fderiv ℝ f x u = c*endMatrixPair (Q.endMetric x) u v
  g_row : ∀ u, fderiv ℝ g x u = d*endMatrixPair (Q.endMetric x) u w
  f_length : otherEndWrittenConormalLength (fun y => (Q.endMetric y)⁻¹) f x = |n|
  g_length : otherEndWrittenConormalLength (fun y => (Q.endMetric y)⁻¹) g x = |m|
  f_Hessian : ∀ u z, fderiv ℝ f x u = 0 → fderiv ℝ f x z = 0 →
    fderiv ℝ (fderiv ℝ f) x u z - fderiv ℝ f x (normCutIntrinsicGamma Q.endMetric x u z) =
      endMatrixPair (Q.endSecond x) u z * n
  g_Hessian : ∀ u z, fderiv ℝ g x u = 0 → fderiv ℝ g x z = 0 →
    fderiv ℝ (fderiv ℝ g) x u z - fderiv ℝ g x (normCutIntrinsicGamma Q.endMetric x u z) =
      endMatrixPair (Q.endSecond x) u z * m

theorem OriginalKIDEndContext.other_end_actual_every_far_boundary_produces_same_signed_cut_room
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
    ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
    l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
    Nonempty (OtherEndActualSignedCutRoom Q x l) := by
  obtain ⟨R,hR,hOrd⟩ := Q.other_end_actual_ordinary_own_positive_scale_and_native_hessian
  obtain ⟨r,_,hCor⟩ := Q.other_end_actual_same_corner_both_positive_scales_and_native_hessians
  refine ⟨max R r,hR.trans (le_max_left _ _),?_⟩
  intro x hx l hX hOutside
  have hO (h : (l.point ∈ Q.raw.HplusClosed ∧ l.point ∉ Q.raw.HminusClosed) ∨
      (l.point ∈ Q.raw.HminusClosed ∧ l.point ∉ Q.raw.HplusClosed)) :
      Nonempty (OtherEndActualSignedCutRoom Q x l) := by
    obtain ⟨f,v,c,n,hf,hCf,hc,hLf,hv,hF,hSign,hH⟩ := hOrd x ((le_max_left R r).trans_lt hx) l hX h
    obtain ⟨W,hW,hlW,hL,hP,hD⟩ := Q.raw.other_end_actual_ordinary_original_exterior_persists_on_closed_window l h
    refine ⟨⟨W,Q.raw.outside,f,f,v,v,c,c,n,n,hW,hlW,Q.raw.actualOutside_isOpen,Subset.rfl,
      hL.trans (congrArg (fun p : M => 𝓝[Q.raw.outside] p) hX),hP,?_,
      hSign.mono (fun _ h => h.trans and_self_iff.symm),hf,hf,hCf,hCf,hc,hc,hv,hv,hF,hF,hLf,hLf,hH,hH⟩⟩
    intro q hq
    exact ⟨original_actual_side_germ_base_point_in_exterior_closure Q.raw.outside q,hD q hq.1⟩
  rcases Q.raw.other_end_actual_original_marked_boundary_has_ordinary_or_corner l hOutside with h|h|h
  · exact hO (Or.inl h)
  · exact hO (Or.inr h)
  · obtain ⟨W,A,f,g,v,w,c,d,hW,hlW,hA,_,hSub,hL,hP,hSign,hf0,hg0,hf,hg,hc,hd,hv,hw,hF,hG,hLf,hLg,hHf,hHg⟩ :=
      hCor x ((le_max_right R r).trans_lt hx) l hX h.1 h.2
    exact ⟨⟨W,A,f,g,v,w,c,d,c,-d,hW,hlW,hA,hSub,hL,
      (fun p hp => hP p hp.2),
      original_actual_persistent_one_branch_detects_same_side_window Q.raw.outside W A hP,
      hSign,hf0,hg0,hf,hg,hc,hd,hv,hw,hF,hG,hLf,hLg,hHf,hHg⟩⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_every_far_boundary_produces_same_signed_cut_room
