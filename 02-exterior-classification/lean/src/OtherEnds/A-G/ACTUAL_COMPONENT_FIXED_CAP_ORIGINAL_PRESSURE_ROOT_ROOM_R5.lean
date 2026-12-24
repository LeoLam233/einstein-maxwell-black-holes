import TOD6_OTHER_END_ACTUAL_COMPONENT_ROOT_ROOM_INTRINSIC_PRESSURE_LIPSCHITZ_R4
import TOD6_OTHER_END_ACTUAL_NATIVE_CUT_PAIR_UNIT_OP_BOUND
import TOD6_OTHER_END_ACTUAL_SAME_LABEL_CAP_LITERAL_TWO_DERIVATIVES_R4
import TOD6_OTHER_END_ACTUAL_NATIVE_PROJECTED_PRICE_BELOW_DISK_RESERVE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Exact local data for disk continuation at a high pressure label.
The metric price and pressure price are fixed before the center.
The original side, labels and the interior area witness all use one
and the same root section. -/
structure OtherEndActualUniformPressureRootRoom
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x₀ : Q.raw.outside)
    (x : SpaceModel) (l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside))
    (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (B C b : ℝ)
    (p : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → ℝ) where
  D : OtherEndActualSignedCutRoom Q x l
  s : LabelPlane → ℝ
  t : LabelPlane → ℝ
  δ : ℝ
  τ : ℝ
  δ_pos : 0 < δ
  τ_pos : 0 < τ
  L : LabelPlane → OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)
  L_cont : ContinuousOn L (ball 0 δ)
  L_zero : L 0 = l
  coord_price : ∀ y z, y ∈ ball 0 δ → z ∈ ball 0 δ →
    dist (x+E (y,max (s y) (t y))) (x+E (z,max (s z) (t z))) ≤ B*dist y z
  pressure_price : ∀ y z, y ∈ ball 0 δ → z ∈ ball 0 δ →
    dist (p (L y)) (p (L z)) ≤ C*dist y z
  whole : ∀ y ∈ ball 0 δ, ∀ u ∈ Ioo (-τ) τ,
    Q.selectedEnd.R₀ < ‖x+E (y,u)‖ ∧ b < ‖x+E (y,u)‖ ∧ Q.selectedEnd.ι (x+E (y,u)) ∈ D.W ∧
    (Q.selectedEnd.ι (x+E (y,u)) ∈ D.A ↔ 0 < D.f (x+E (y,u)) ∧ 0 < D.g (x+E (y,u)))
  root : ∀ y ∈ ball 0 δ,
    s y ∈ Ioo (-τ) τ ∧ t y ∈ Ioo (-τ) τ ∧
    D.f (x+E (y,s y)) = 0 ∧ D.g (x+E (y,t y)) = 0 ∧
    StrictMonoOn (fun u => D.f (x+E (y,u))) (Ioo (-τ) τ) ∧
    StrictMonoOn (fun u => D.g (x+E (y,u))) (Ioo (-τ) τ) ∧
    (L y).point = Q.selectedEnd.ι (x+E (y,max (s y) (t y))) ∧
    (L y).germ = 𝓝[D.A] (L y).point ∧ (L y).point ∉ Q.raw.outside ∧
    L y ∈ closure {k | ∃ a ∈ Q.raw.cutComponent x₀, a.val = k.point} ∧
    (b < ‖x+E (y,τ/2)‖ ∧ ∃ a ∈ Q.raw.cutComponent x₀,
      a.val = Q.selectedEnd.ι (x+E (y,τ/2)))

theorem OriginalKIDEndContext.other_end_actual_fixed_cap_pays_uniform_pressure_root_room_for_test
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x₀ : Q.raw.outside) (U : SpaceModel → SpaceModel)
    (e : SpaceModel) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel) (he : E (0,1) = e)
    (a c b : ℝ) (ha : 0 < a) (hc : 0 < c)
    (p : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → ℝ)
    (hp : ∀ u : SpaceModel, b < ‖u‖ → Q.selectedEnd.R₀ < ‖u‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι u → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} → ∃ d,
        OtherEndWrittenInwardPressureAt Q.selectedEnd.ι u d l.germ (fun z => (Q.endMetric z)⁻¹)
          U (p l))
    (r₂ C₂ : ℝ) (hC₂ : 0 < C₂)
    (hJets : ∀ x : SpaceModel, r₂ < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      ∀ D : OtherEndActualSignedCutRoom Q x l,
      let I := fun u => (Q.endMetric u)⁻¹
      ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.f U) x ∧
      ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.g U) x ∧
      (∀ w, fderiv ℝ D.f x w = 0 →
        |fderiv ℝ (otherEndWrittenInwardPairing I D.f U) x w| ≤ C₂*‖x‖^(-1-Q.selectedEnd.exponent)*‖w‖) ∧
      ∀ w, fderiv ℝ D.g x w = 0 →
        |fderiv ℝ (otherEndWrittenInwardPairing I D.g U) x w| ≤ C₂*‖x‖^(-1-Q.selectedEnd.exponent)*‖w‖) :
    ∃ R ≥ Q.selectedEnd.R₀, ∃ B ≥ 0, ∀ x : SpaceModel, R < ‖x‖ → b < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} →
      (∀ v, OtherEndExactWrittenSideUnitNormalAt Q.selectedEnd.ι x l.germ (Q.endMetric x) v →
        a ≤ endMatrixPair (Q.endMetric x) e v) →
      Nonempty (OtherEndActualUniformPressureRootRoom Q x₀ x l E B c b p) := by
  obtain ⟨r₀,hr₀,hD⟩ := Q.other_end_actual_every_far_boundary_produces_same_signed_cut_room
  obtain ⟨r₁,_,C,hC,hOp⟩ := Q.other_end_actual_native_cut_pair_all_far_unit_op_bound
  let K : NNReal := ⟨C*‖E.toContinuousLinearMap‖/a+1,by positivity⟩
  let B := ‖E.toContinuousLinearMap‖*max 1 (K:ℝ)
  obtain ⟨r₃,hSmall⟩ := other_end_actual_native_projected_first_price_eventually_below_reserve
    Q.selectedEnd.exponent (C₂*B) c Q.selectedEnd.af.1 hc
  let R := max (max r₀ r₁) (max r₂ r₃)
  refine ⟨R,hr₀.trans ((le_max_left _ _).trans (le_max_left _ _)),B,by dsimp [B]; positivity,?_⟩
  intro x hx hb l hX hO hCl hCap
  have h0 : r₀ < ‖x‖ := ((le_max_left r₀ r₁).trans (le_max_left _ _)).trans_lt hx
  have h1 : r₁ < ‖x‖ := ((le_max_right r₀ r₁).trans (le_max_left _ _)).trans_lt hx
  have h2 : r₂ < ‖x‖ := ((le_max_left r₂ r₃).trans (le_max_right _ _)).trans_lt hx
  have h3 : r₃ < ‖x‖ := ((le_max_right r₂ r₃).trans (le_max_right _ _)).trans_lt hx
  obtain ⟨D⟩ := hD x h0 l hX hO
  let F := otherEndNativeCutPair (Q.endMetric x)
  obtain ⟨hSym,hBound⟩ := hOp x h1
  have hRead (u v : SpaceModel) : F u v = endMatrixPair (Q.endMetric x) u v :=
    other_end_actual_native_cut_pair_reads_same_matrix _ _ _
  have hf := D.f_smooth.differentiableAt (by simp)
  have hg := D.g_smooth.differentiableAt (by simp)
  obtain ⟨hv,hw,hFe,hGe⟩ := other_end_actual_same_label_cap_gives_two_literal_inward_derivatives
    Q.selectedEnd.ι x e l.germ D.A (Q.endMetric x) D.f D.g D.v D.w D.c D.d a
    D.germ.symm D.signs D.f0 D.g0 hf hg D.c_pos D.d_pos ha D.v_unit D.w_unit D.f_row D.g_row hCap
  have hdf (u : SpaceModel) : fderiv ℝ D.f x u = D.c*F D.v u := by
    rw [hSym D.v u,hRead]; exact D.f_row u
  have hdg (u : SpaceModel) : fderiv ℝ D.g x u = D.d*F D.w u := by
    rw [hSym D.w u,hRead]; exact D.g_row u
  have hV (u : SpaceModel) : |F D.v u| ≤ C*‖u‖ := by
    rw [hSym D.v u]
    exact hBound D.v ((hRead _ _).trans D.v_unit) u
  have hW (u : SpaceModel) : |F D.w u| ≤ C*‖u‖ := by
    rw [hSym D.w u]
    exact hBound D.w ((hRead _ _).trans D.w_unit) u
  have hK : C*‖E.toContinuousLinearMap‖/a < (K:ℝ) := lt_add_of_pos_right _ zero_lt_one
  have hv' : a ≤ F D.v e := by rw [hSym D.v e,hRead]; exact hv
  have hw' : a ≤ F D.w e := by rw [hSym D.w e,hRead]; exact hw
  obtain ⟨f,g,hf0,hg0,hfC,hgC,hFj,hGj,δ,hδ,τ,hτ,L,hL,hL0,hDist,hWhole,hGeom⟩ :=
    D.actual_projected_geometry_and_whole_room_from_one_fixed_axis x₀ hX hCl b (hr₀.trans_lt h0) hb
      e E he F a C K ha hC.le hK hv' hw' hV hW hdf hdg
  obtain ⟨hP₁,hP₂,hD₁,hD₂⟩ := hJets x h2 l D
  let V := C₂*‖x‖^(-1-Q.selectedEnd.exponent)
  have hV' : 0 ≤ V := mul_nonneg hC₂.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hPrice : V*(‖E.toContinuousLinearMap‖*max 1 (K:ℝ)) < c := by
    have h := hSmall x h3
    change (C₂*B)*‖x‖^(-1-Q.selectedEnd.exponent) < c at h
    dsimp only [V]
    change (C₂*‖x‖^(-1-Q.selectedEnd.exponent))*B < c
    rwa [mul_right_comm]
  obtain ⟨r,hr,hrδ,hP⟩ := D.actual_same_geometry_room_has_intrinsic_pressure_lipschitz
    x₀ E e f g δ τ K c V b hδ hV' hPrice hf0 hg0 (hfC.of_le (by simp)) (hgC.of_le (by simp))
    hFj.le hGj.le hFe hGe U p
    hp L
    (fun y hy u hu => ⟨(hWhole y hy u hu).1,(hWhole y hy u hu).2.1⟩)
    (fun y hy => by
      obtain ⟨hs',ht',hf',hg',hF',hG',hY,hGerm,hOut,hRootCl,_⟩ := hGeom y hy
      exact ⟨hs',ht',hf',hg',hF',hG',hY,hGerm,hOut,hRootCl⟩) hP₁ hP₂ hD₁ hD₂
  exact ⟨⟨D,f,g,r,τ,hr,hτ,L,hL.mono (ball_subset_ball hrδ),hL0,
    (fun y z hy hz => hDist y z (ball_subset_ball hrδ hy) (ball_subset_ball hrδ hz)),
    (fun y z hy hz => hP y hy z hz),
    (fun y hy u hu => hWhole y (ball_subset_ball hrδ hy) u hu),
    (fun y hy => hGeom y (ball_subset_ball hrδ hy))⟩⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_fixed_cap_pays_uniform_pressure_root_room_for_test
