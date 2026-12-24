import TOD6_OTHER_END_ACTUAL_SAME_BOUNDARY_CARRIER_CLOSED_MARKED_R3
import TOD6_OTHER_END_ACTUAL_ROOT_PRESSURE_CONTINUOUS_FROM_CENTER_C1_R5
import TOD6_OTHER_END_ACTUAL_CENTERED_ROOT_LEFT_INVERSE_ORIGINAL_BOUNDARY_R5
import TOD6_OTHER_END_ACTUAL_PROJECTED_GEOMETRY_FROM_SIGNED_ROOM_R7
import TOD6_OTHER_END_ACTUAL_PRESSURE_CONTINUOUS_LOCAL_PROJECTED_READBACK
import TOD6_OTHER_END_ACTUAL_FIXED_PROJECTION_NATIVE_CARTESIAN_PRODUCT
import TOD6_OTHER_END_ACTUAL_NATIVE_CUT_PAIR_UNIT_OP_BOUND
import TOD6_OTHER_END_ACTUAL_INTRINSIC_PRESSURE_ANY_EXACT_TWO_FIELDS_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- The pressure on the original component has genuine continuity,
before choosing any global fixed cap. Its local direction is furnished
by the original intrinsic pressure receipt, rather than a new uniform
transversality assumption. -/
theorem OriginalKIDEndContext.other_end_actual_intrinsic_pressure_continuous_on_same_far_carrier
    (Q : OriginalKIDEndContext (M:=M) (S:=S))
    (x₀ : Q.raw.outside) (U : SpaceModel → SpaceModel) (b : ℝ)
    (p : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) → ℝ)
    (hp : ∀ x : SpaceModel, b < ‖x‖ → Q.selectedEnd.R₀ < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      l ∈ closure {k | ∃ q ∈ Q.raw.cutComponent x₀, q.val = k.point} → ∃ e,
        OtherEndWrittenInwardPressureAt Q.selectedEnd.ι x e l.germ (fun y => (Q.endMetric y)⁻¹) U (p l))
    (r₁ : ℝ)
    (hJets : ∀ x : SpaceModel, r₁ < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      ∀ D : OtherEndActualSignedCutRoom Q x l,
        ContDiffAt ℝ 1 (otherEndWrittenInwardPairing (fun y => (Q.endMetric y)⁻¹) D.f U) x ∧
        ContDiffAt ℝ 1 (otherEndWrittenInwardPairing (fun y => (Q.endMetric y)⁻¹) D.g U) x) :
    ∃ R ≥ max b Q.selectedEnd.R₀, ∀ r R' : ℝ, R < r →
      ContinuousOn p (Q.raw.otherEndActualBoundaryCarrier Q.selectedEnd x₀ r R') := by
  obtain ⟨R₀,_,hD⟩ := Q.other_end_actual_every_far_boundary_produces_same_signed_cut_room
  obtain ⟨R₁,_,C,hC,hOp⟩ := Q.other_end_actual_native_cut_pair_all_far_unit_op_bound
  let R := max (max b Q.selectedEnd.R₀) (max (max R₀ R₁) r₁)
  have hRb : b ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRF : Q.selectedEnd.R₀ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR₀ : R₀ ≤ R := (le_max_left R₀ R₁).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hR₁ : R₁ ≤ R := (le_max_right R₀ R₁).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hr₁ : r₁ ≤ R := (le_max_right (max R₀ R₁) r₁).trans (le_max_right _ _)
  refine ⟨R,le_max_left _ _,?_⟩
  intro r R' hr
  let K := Q.raw.otherEndActualBoundaryCarrier Q.selectedEnd x₀ r R'
  have hFar : Q.selectedEnd.R₀ < r := hRF.trans_lt hr
  obtain ⟨_,G,hG,hRead⟩ := Q.raw.other_end_actual_same_component_boundary_carrier_closed_marked
    Q.selectedEnd x₀ r R' hFar Q.raw.actualOutside_isOpen
  have hMark (l) (hl : l ∈ K) : Q.selectedEnd.R₀ < ‖G l‖ ∧ l.point = Q.selectedEnd.ι (G l) ∧
      l.point ∉ Q.raw.outside ∧ l ∈ closure {q | ∃ t ∈ Q.raw.cutComponent x₀, t.val = q.point} := by
    have heq : {k : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside) | ∃ t ∈ Q.raw.cutComponent x₀, t.val = k.point} =
        {k | ∃ t ∈ Q.raw.cutComponent x₀, k.point = t.val} := by
      ext k
      constructor <;> rintro ⟨u,hu,he⟩ <;> exact ⟨u,hu,he.symm⟩
    exact ⟨hFar.trans_le (hRead l hl).1,(hRead l hl).2.2,hl.2,heq.symm ▸ hl.1.2⟩
  apply other_end_actual_pressure_continuous_from_same_local_projected_readback K p
  intro l hl
  let x := G l
  have hx : R < ‖x‖ := hr.trans_le (hRead l hl).1
  obtain ⟨hFx,hX,hOut,hCl⟩ := hMark l hl
  have hbx : b < ‖x‖ := hRb.trans_lt hx
  obtain ⟨D⟩ := hD x (hR₀.trans_lt hx) l hX hOut
  obtain ⟨e,hP⟩ := hp x hbx hFx l hX hOut hCl
  let j := Q.selectedEnd.ι
  let I := fun u => (Q.endMetric u)⁻¹
  have hj : ContinuousAt j x :=
    (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hFx)).continuousAt
  have hf := D.f_smooth.differentiableAt (by simp)
  have hg := D.g_smooth.differentiableAt (by simp)
  have hNC (f : SpaceModel → ℝ) (v : SpaceModel) (c : ℝ) (hc : 0 < c)
      (hv : endMatrixPair (Q.endMetric x) v v = 1)
      (hDf : ∀ w, fderiv ℝ f x w = c*endMatrixPair (Q.endMetric x) w v) :
      fderiv ℝ f x ≠ 0 := by
    intro h
    have hE := hDf v
    rw [h,_root_.zero_apply,hv,mul_one] at hE
    exact hc.ne' hE.symm
  obtain ⟨hFe,hGe,_,_⟩ := other_end_actual_intrinsic_pressure_reads_any_exact_two_continued_fields
    j x e D.A l.germ I U (p l) hj hP D.f D.g D.germ.symm D.signs hf hg D.f0 D.g0
    (hNC D.f D.v D.c D.c_pos D.v_unit D.f_row) (hNC D.g D.w D.d D.d_pos D.w_unit D.g_row)
  have he : e ≠ 0 := by intro he; rw [he,map_zero] at hFe; exact lt_irrefl _ hFe
  obtain ⟨π,E,_,_,_,hπ,hE⟩ := other_end_actual_fixed_projection_has_native_cartesian_product e he
  let F := otherEndNativeCutPair (Q.endMetric x)
  obtain ⟨hSym,hOp'⟩ := hOp x (hR₁.trans_lt hx)
  have hFr (u v : SpaceModel) : F u v = endMatrixPair (Q.endMetric x) u v :=
    other_end_actual_native_cut_pair_reads_same_matrix _ _ _
  have hF (u : SpaceModel) : fderiv ℝ D.f x u = D.c*F D.v u := by
    rw [hSym D.v u,hFr]; exact D.f_row u
  have hG' (u : SpaceModel) : fderiv ℝ D.g x u = D.d*F D.w u := by
    rw [hSym D.w u,hFr]; exact D.g_row u
  rw [hF] at hFe
  rw [hG'] at hGe
  have hF' : 0 < F D.v e := pos_of_mul_pos_right hFe D.c_pos.le
  have hG'' : 0 < F D.w e := pos_of_mul_pos_right hGe D.d_pos.le
  let a := min (F D.v e) (F D.w e)
  have ha : 0 < a := lt_min hF' hG''
  let B : NNReal := ⟨C*‖E.toContinuousLinearMap‖/a+1,by positivity⟩
  have hB : C*‖E.toContinuousLinearMap‖/a < (B:ℝ) := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨s,t,hs0,ht0,hs,ht,_,_,δ,hδ,τ,hτ,L,hL,hL0,_,hWhole,hRoot⟩ :=
    D.actual_projected_geometry_and_whole_room_from_one_fixed_axis x₀ hX hCl b hFx hbx e E hE
      F a C B ha hC.le hB (min_le_left _ _) (min_le_right _ _)
      (fun u => by rw [hSym]; exact hOp' D.v ((hFr _ _).trans D.v_unit) u)
      (fun u => by rw [hSym]; exact hOp' D.w ((hFr _ _).trans D.w_unit) u)
      hF hG'

  have hHeF : 0 < fderiv ℝ D.f x e := (hF e).symm ▸ hFe
  have hHeG : 0 < fderiv ℝ D.g x e := (hG' e).symm ▸ hGe
  obtain ⟨hPf,hPg⟩ := hJets x (hr₁.trans_lt hx) l D
  have hLP : ContinuousAt (p ∘ L) 0 := by
    apply other_end_actual_root_pressure_continuous_from_exact_center_C1 j D.A E x e D.f D.g s t
      I U (p ∘ L) (-τ) τ δ hδ hs0 ht0 (hs.of_le (by simp)) (ht.of_le (by simp))
      (D.f_smooth.of_le (by simp)) (D.g_smooth.of_le (by simp)) hHeF hHeG D.signs hPf hPg
    intro y hy R'
    obtain ⟨hsy,hty,hF0,hG0,hMf,hMg,hY,hYG,hYout,hClY,_⟩ := hRoot y hy
    have hR' : max (s y) (t y) ∈ Ioo (-τ) τ :=
      ⟨hsy.1.trans_le (le_max_left _ _),max_lt hsy.2 hty.2⟩
    obtain ⟨hfar,hb',_,_⟩ := hWhole y hy _ hR'
    have hJ : ContinuousAt j R' :=
      (Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hfar)).continuousAt
    obtain ⟨w,hw⟩ := hp R' hb' hfar (L y) hY hYout hClY
    rw [hYG,hY] at hw
    exact ⟨hsy,hty,hF0,hG0,hMf,hMg,hJ,w,hw⟩
  obtain ⟨W,hW,hBack⟩ := D.actual_centered_root_left_inverse_on_original_boundary x₀ K hl G hG rfl hMark
    E π hπ δ τ hδ hτ s t L
    (fun y hy => by
      obtain ⟨hs',ht',hf',hg',hF',hG',_,_,_,_,_⟩ := hRoot y hy
      exact ⟨hs',hf',ht',hg',hF',hG'⟩)
    (fun y hy => ⟨(hRoot y hy).2.2.2.2.2.2.1,(hRoot y hy).2.2.2.2.2.2.2.1⟩)
    (fun y hy z hz => (hWhole y hy z hz).2.2.2)
  let πloc (q : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside)) := π (G q)-π x
  have hπloc0 : πloc l = 0 := sub_self _
  refine ⟨W,hW,πloc,p ∘ L,?_,(by rw [hπloc0]; exact hLP),?_⟩
  · exact (π.continuous.continuousAt.comp_continuousWithinAt (hG l hl)).sub continuousWithinAt_const
  · intro q hq
    exact congrArg p (hBack q hq).2.symm

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_intrinsic_pressure_continuous_on_same_far_carrier
