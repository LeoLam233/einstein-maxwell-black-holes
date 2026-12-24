import TOD6_OTHER_END_ACTUAL_EVERY_FAR_BOUNDARY_SIGNED_CUT_ROOM_R4
import TOD6_OTHER_END_ACTUAL_SHRUNK_TWO_SIGNED_ROOTS_IN_NATIVE_NEIGHBORHOOD
import TOD6_OTHER_END_ACTUAL_PHYSICAL_EPIGRAPH_ROOT_AND_AREA_WITNESS_R4
import TOD6_OTHER_END_ACTUAL_TWO_ROOT_BOUNDARY_PROJ_INJ
open Set Filter Function Metric
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1150000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A local projected root room derived from the literal ordinary or
corner signed fields. All retained labels and all interior witnesses are
attached to the same actual original cut component. -/
theorem OtherEndActualSignedCutRoom.actual_projected_geometry_and_whole_room_from_one_fixed_axis
    {Q : OriginalKIDEndContext (M:=M) (S:=S)} {x : SpaceModel}
    {l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)}
    (D : OtherEndActualSignedCutRoom Q x l)
    (x₀ : Q.raw.outside) (hx : l.point = Q.selectedEnd.ι x)
    (hComp : l ∈ closure {k : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) |
      ∃ p ∈ Q.raw.cutComponent x₀, p.val = k.point})
    (b : ℝ) (hFar : Q.selectedEnd.R₀ < ‖x‖) (hb : b < ‖x‖)
    (e : SpaceModel) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (he : E (0,1) = e)
    (F : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ) (a C : ℝ) (P : NNReal)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hUpper : C*‖E.toContinuousLinearMap‖/a < (P:ℝ))
    (hv : a ≤ F D.v e) (hw : a ≤ F D.w e)
    (hV : ∀ u, |F D.v u| ≤ C*‖u‖) (hW : ∀ u, |F D.w u| ≤ C*‖u‖)
    (hdf : ∀ u, fderiv ℝ D.f x u = D.c*F D.v u)
    (hdg : ∀ u, fderiv ℝ D.g x u = D.d*F D.w u) :
    ∃ s t : LabelPlane → ℝ, s 0 = 0 ∧ t 0 = 0 ∧
      ContDiffAt ℝ ∞ s 0 ∧ ContDiffAt ℝ ∞ t 0 ∧
      ‖fderiv ℝ s 0‖ < (P:ℝ) ∧ ‖fderiv ℝ t 0‖ < (P:ℝ) ∧
      ∃ δ > 0, ∃ τ > 0, ∃ L : LabelPlane →
        OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      ContinuousOn L (ball 0 δ) ∧ L 0 = l ∧
      (∀ y z, y ∈ ball 0 δ → z ∈ ball 0 δ →
        dist (x+E (y,max (s y) (t y))) (x+E (z,max (s z) (t z))) ≤
          (‖E.toContinuousLinearMap‖ * max 1 (P:ℝ)) * dist y z) ∧
      (∀ y ∈ ball 0 δ, ∀ u ∈ Ioo (-τ) τ,
        Q.selectedEnd.R₀ < ‖x+E (y,u)‖ ∧ b < ‖x+E (y,u)‖ ∧ Q.selectedEnd.ι (x+E (y,u)) ∈ D.W ∧
        (Q.selectedEnd.ι (x+E (y,u)) ∈ D.A ↔ 0 < D.f (x+E (y,u)) ∧ 0 < D.g (x+E (y,u)))) ∧
      ∀ y ∈ ball 0 δ,
        s y ∈ Ioo (-τ) τ ∧ t y ∈ Ioo (-τ) τ ∧
        D.f (x+E (y,s y)) = 0 ∧ D.g (x+E (y,t y)) = 0 ∧
        StrictMonoOn (fun u => D.f (x+E (y,u))) (Ioo (-τ) τ) ∧
        StrictMonoOn (fun u => D.g (x+E (y,u))) (Ioo (-τ) τ) ∧
        (L y).point = Q.selectedEnd.ι (x+E (y,max (s y) (t y))) ∧
        (L y).germ = 𝓝[D.A] (L y).point ∧
        (L y).point ∉ Q.raw.outside ∧
        L y ∈ closure {k | ∃ p ∈ Q.raw.cutComponent x₀, p.val = k.point} ∧
        (b < ‖x+E (y,τ/2)‖ ∧ ∃ p ∈ Q.raw.cutComponent x₀,
          p.val = Q.selectedEnd.ι (x+E (y,τ/2))) := by
  let j := Q.selectedEnd.ι
  let Z := j ⁻¹' D.A
  let Good : Set SpaceModel := {y | Q.selectedEnd.R₀ < ‖y‖ ∧ b < ‖y‖ ∧ j y ∈ D.W ∧
    (j y ∈ D.A ↔ 0 < D.f y ∧ 0 < D.g y)}
  have hJ : ContinuousAt j x :=
    (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hFar)).continuousAt
  have hWx : j x ∈ D.W := by
    change Q.selectedEnd.ι x ∈ D.W
    exact hx ▸ D.here
  have hGood : Good ∈ 𝓝 x := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hFar,
      (isOpen_lt continuous_const continuous_norm).mem_nhds hb,hJ (D.W_open.mem_nhds hWx),
      D.signs] with y h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨s,t,hs,ht,hS,hT,hDs,hDt,δ,hδ,τ,hτ,hLip,hDist,hMap,hRoom⟩ :=
    other_end_actual_two_signed_roots_shrink_inside_native_open_room Z D.f D.g x e D.v D.w
      E he D.f0 D.g0 D.f_smooth D.g_smooth F D.c D.d a C P D.c_pos D.d_pos ha hC hUpper
      hv hw hV hW hdf hdg D.signs Good hGood
  have hPt (y : LabelPlane) (hy : y ∈ ball 0 δ) (u : ℝ) (hu : u ∈ Ioo (-τ) τ) :
      Q.selectedEnd.R₀ < ‖x+E (y,u)‖ ∧ b < ‖x+E (y,u)‖ ∧ j (x+E (y,u)) ∈ D.W ∧
      (j (x+E (y,u)) ∈ D.A ↔ 0 < D.f (x+E (y,u)) ∧ 0 < D.g (x+E (y,u))) :=
    hMap y hy u hu
  have hRoots (y : LabelPlane) (hy : y ∈ ball 0 δ) :
      -τ < max (s y) (t y) ∧ max (s y) (t y) < τ/2 := by
    obtain ⟨h₁,h₂⟩ := (hRoom y hy).1
    exact ⟨(by linarith only [hτ,h₁.1,le_max_left (s y) (t y)]),max_lt h₁.2 h₂.2⟩
  have hGerm : l.germ = 𝓝[D.A] l.point :=
    D.germ.trans (congrArg (fun p => 𝓝[D.A] p) hx.symm)
  have hBase : max (s 0) (t 0) = 0 := by simp only [hs,ht,max_self]
  have hMid : τ/2 ∈ Ioo (-τ) τ := by constructor <;> linarith only [hτ]
  obtain ⟨L,hL,hL0,hRead⟩ := Q.raw.other_end_actual_same_projected_epigraph_root_and_interior_area_witness
    Q.selectedEnd x₀ l x hx hComp D.A D.W D.A_open D.A_inside hGerm D.persist E
    (fun y => max (s y) (t y)) (ball 0 δ) isOpen_ball (convex_ball _ _).isPreconnected
    (mem_ball_self hδ) hBase hLip.continuousOn τ (τ/2) hτ hMid.2 hRoots
    (fun y hy u hu => (hPt y hy u hu).1) (fun y hy u hu => (hPt y hy u hu).2.2.1)
    (fun y hy => (hRoom y hy).2.2.2.2.2)
  refine ⟨s,t,hs,ht,hS,hT,hDs,hDt,δ,hδ,τ,hτ,L,hL,hL0,hDist,hPt,?_⟩
  intro y hy
  obtain ⟨⟨h₁,h₂⟩,hF,hG,hM,hN,_⟩ := hRoom y hy
  obtain ⟨hY,hYg,hOut,hCls,hInt⟩ := hRead y hy
  have hIn (u : ℝ) (hu : u ∈ Ioo (-τ/2) (τ/2)) : u ∈ Ioo (-τ) τ :=
    ⟨by linarith only [hu.1,hτ],by linarith only [hu.2,hτ]⟩
  exact ⟨hIn _ h₁,hIn _ h₂,hF,hG,hM,hN,hY,hYg,hOut,hCls,(hPt y hy _ hMid).2.1,hInt⟩

end
end EMClassification
#print axioms EMClassification.OtherEndActualSignedCutRoom.actual_projected_geometry_and_whole_room_from_one_fixed_axis
