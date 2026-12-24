import TOD4_TOD5_S1_ACTUAL_THE_SAME_FINITE_ZERO_SHEET_HAS_ONE_CONNECTED_PHYSICAL_ROOM_ABOVE_ITS_ORIGINAL_SIGNED_ROOTS_R3
import TOD6_OTHER_END_ACTUAL_NATIVE_ORDINARY_INTRINSIC_PRESSURE_AT_LABEL_R4
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_VISIBLE_ORDINARY_HORIZON_POINT_CONSTRUCTS_ITS_OWN_GENUINE_NULL_GENERATOR_SCREEN_AND_TRANSVERSE_NORMALIZED_ON_THE_SAME_SMOOTH_PHYSICAL_HEIGHT_AND_STATIONARY_FIELD_R3

namespace EMClassification
open Set Function Filter Topology Metric Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 16000000 in
/-- At one smooth ordinary finite face, subtract the multiple of
the same true null generator from the original timelike column to
make the vector tangent to the finite cut. Its defining derivative
in the active exterior sign then equals that of the original column.
This is the one-face version of the actual double-face half-room. -/
theorem ClassificationInput.ActualHorizonGraphBox.actualS1_the_same_ordinary_face_and_spacelike_finite_section_pay_one_full_connected_half_room
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (regular : D.OriginalSmoothPhysicalHorizon)
    (K : Set M) (ρ : M→ℝ)
    (Sρ : ContMDiffAt STModel RModel ∞ ρ p) (zρ : ρ p=0)
    (real : ∀ᶠ q in 𝓝 p,ρ q=0↔q∈K)
    (space : ∀ v : TVec p,v≠0→mfderiv STModel RModel ρ p v=0→0<H.g p v v)
    (Good : Set M) (good : Good∈𝓝 p) :
    ∃ P : ActualS1FiniteHalfRoom p K H.outside,P.U⊆Good := by
  let e := extChartAt STModel p
  let z := e p
  let J := fluxBoxFrame 1 (by norm_num)
  let L := J.trans D.L
  let G := nullFluxBoxMetric (coordTensor H.g p) z D.L
  let A := horizonActualGraphDefining D.b
  let k₀ := chartGradient G A 0
  let k := D.L k₀
  let W := L (1,0)
  let θ := ρ ∘ e.symm
  have ps : p∈e.source := mem_extChartAt_source p
  have tg : z∈e.target := e.map_source ps
  have ep : e.symm z=p := e.left_inv ps
  have iS : ContMDiffAt STModel STModel ∞ e.symm z :=
    (contMDiffOn_extChartAt_symm (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds tg)
  have ph : ContMDiffAt STModel RModel ∞ ρ (e.symm z) := ep.symm ▸ Sρ
  have Sθ : ContDiffAt ℝ ∞ θ z := contMDiffAt_iff_contDiffAt.mp (ph.comp z iS)
  have θ0 : θ z=0 := by change ρ (e.symm z)=0; rw [ep]; exact zρ
  have θread (v : SpaceTimeModel) : fderiv ℝ θ z v=mfderiv STModel RModel ρ p (chartBackward p p v) := by
    have P := mfderiv_comp_apply z (ph.mdifferentiableAt (by simp)) (iS.mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at P
    change fderiv ℝ θ z v=mfderiv STModel RModel ρ (e.symm z) (chartBackward p p v) at P
    rw [ep] at P
    exact P
  have θker (v : SpaceTimeModel) (V : v≠0) (zero : fderiv ℝ θ z v=0) :
      0<chartB (coordTensor H.g p) z v v := by
    have B : chartBackward p p v≠0 := by
      intro E
      have P := congrArg (chartForward p p) E
      rw [chartForward_backward p p ps,map_zero] at P
      exact V P
    rw [chartB_read_at_source _ p p ps]
    exact space _ B ((θread _).symm.trans zero)
  have eN : Tendsto e.symm (𝓝 z) (𝓝 p) := ep ▸ iS.continuousAt.tendsto
  obtain ⟨f,f0,cf,df,sign⟩ := D.actual_ordinary_own_smooth_horizon_signed_boundary regular
  obtain ⟨r,hr,hb,hR⟩ := regular
  let X := fun u : SpaceModel=>J (D.b u,u)
  have X0 : X 0=0 := by change J (D.b 0,0)=_; rw [D.center,←Prod.zero_eq_mk,map_zero]
  have hb0 := (hb.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt (by simp)
  have zD := D.written_box 0 (mem_closedBall_self D.radius_pos.le)
  have conn := (H.actual_horizon_affine_connection_and_jet p z D.L zD).1
  have unit : IsUnit (G 0).det := isUnit_iff_ne_zero.mpr
    (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p zD)).ne
  have key (u : SpaceTimeModel) : chartB G 0 k₀ u = fderiv ℝ A 0 u :=
    (conn.symm _ _).trans (chartGradient_pair G A 0 u unit)
  have hN : chartB G 0 k₀ k₀=0 := by
    have Q := (hR 0 (mem_ball_self hr)).1
    change chartB G (X 0) (chartGradient G A (X 0)) (chartGradient G A (X 0))=0 at Q
    rwa [X0] at Q
  have aJ : fderiv ℝ A 0 (eAxis 0)=1 := by
    have Q := horizon_graph_gradient_defining_vertical_unit D.b 0 hb0
    change fderiv ℝ A (X 0) (eAxis 0)=1 at Q
    rwa [X0] at Q
  have knz : k≠0 := by
    intro zero
    have c : k₀=0:=D.L.injective (zero.trans D.L.map_zero.symm)
    have w := (key (eAxis 0)).trans aJ
    rw [c,map_zero,zero_apply] at w
    exact zero_ne_one w
  have kin : chartB (coordTensor H.g p) z k k=0 := by
    rw [nullFluxBoxMetric_bilinear,map_zero,add_zero] at hN
    exact hN
  have kθ : fderiv ℝ θ z k≠0 := fun zero=> (ne_of_gt (θker _ knz zero)) kin
  have fRead (u : SpaceTimeModel) : fderiv ℝ f z (D.L u)= -fderiv ℝ A 0 u := by
    have d := (horizon_actual_graph_defining_fderiv D.b 0 hb0).2
    change HasFDerivAt A _ (X 0) at d
    rw [X0] at d
    rw [df,d.fderiv,neg_apply]
    have E : L.symm (D.L u)=J.symm u := by
      change J.symm (D.L.symm (D.L u))=J.symm u
      rw [D.L.symm_apply_apply]
    change -((L.symm (D.L u)).1-fderiv ℝ D.b 0 (L.symm (D.L u)).2)=_
    have Q : (J.symm u).2=nullAreaGraphProjection u := by
      ext i
      rw [(nullArea_fluxBoxFrame_one_symm_coords u).2,nullAreaGraphProjection_apply]
    rw [E,(nullArea_fluxBoxFrame_one_symm_coords u).1,Q]
    rfl
  have kw : fderiv ℝ f z k=0 := by rw [fRead,←key,hN,neg_zero]
  have axis : J (1,0)=eAxis 0 := by
    apply J.symm.injective
    rw [J.symm_apply_apply]
    apply Prod.ext
    · rw [(nullArea_fluxBoxFrame_one_symm_coords (eAxis 0)).1]
      simp [eAxis]
    · change (0:SpaceModel)= (J.symm (eAxis 0)).2
      ext i
      rw [(nullArea_fluxBoxFrame_one_symm_coords (eAxis 0)).2]
      simp [eAxis]
  have wn : W≠0 := by
    intro n
    have W0 : (1,0)=(0:ℝ×SpaceModel) := L.injective (n.trans L.map_zero.symm)
    exact one_ne_zero (congrArg Prod.fst W0)
  have Wθ : fderiv ℝ θ z W≠0 := by
    intro zero
    have Z := θker _ wn zero
    change 0<chartB (coordTensor H.g p) z (D.L (J (1,0))) (D.L (J (1,0))) at Z
    rw [axis] at Z
    exact (not_lt_of_ge D.verticalTimelike.le) Z
  have Wf : fderiv ℝ f z W= -1 := by
    change fderiv ℝ f z (D.L (J (1,0)))= -1
    rw [axis,fRead,aJ]
  let v := -W+(fderiv ℝ θ z W/fderiv ℝ θ z k) • k
  have Qt : fderiv ℝ θ z v=0 := by
    change fderiv ℝ θ z (-W+(fderiv ℝ θ z W/fderiv ℝ θ z k) • k)=0
    rw [map_add,map_neg,map_smul,smul_eq_mul,div_mul_cancel₀ _ kθ,neg_add_cancel]
  have Qf : 0<fderiv ℝ f z v := by
    change 0<fderiv ℝ f z (-W+(fderiv ℝ θ z W/fderiv ℝ θ z k) • k)
    rw [map_add,map_neg,map_smul,smul_eq_mul,kw,mul_zero,add_zero,Wf,neg_neg]
    exact zero_lt_one
  exact actualS1_actual_tangent_for_both_true_signs_owns_the_whole_connected_half_room
    p K H.outside θ f f L v Good good θ0 f0 f0 Sθ cf cf (eN.eventually real)
    (sign.mono fun _ S=>S.trans ⟨fun h=>⟨h,h⟩,And.left⟩) Wθ Qt Qf Qf

/-- The future and past ordinary branches really are the whole old
exterior germ at this label. Reversal selects the other genuine
graph without changing the underlying metric or open DOC. -/
theorem ClassificationInput.actualS1_each_ordinary_finite_label_returns_the_same_smooth_section_with_its_one_true_active_half_room
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (ordinary : (l.point∈H.HplusClosed∧l.point∉H.HminusClosed) ∨
      (l.point∈H.HminusClosed∧l.point∉H.HplusClosed))
    (K : Set M) (ρ : M→ℝ)
    (Sρ : ContMDiffAt STModel RModel ∞ ρ l.point) (zρ : ρ l.point=0)
    (real : ∀ᶠ q in 𝓝 l.point,ρ q=0↔q∈K)
    (space : ∀ v : TVec l.point,v≠0→mfderiv STModel RModel ρ l.point v=0→0<H.g l.point v v)
    (Good : Set M) (good : Good∈𝓝 l.point) :
    l.germ=𝓝[H.outside] l.point ∧ ∃ P : ActualS1FiniteHalfRoom l.point K H.outside,P.U⊆Good := by
  refine ⟨H.other_end_actual_ordinary_label_is_single_exterior_germ l ordinary,?_⟩
  obtain ⟨future,past⟩ := H.other_end_actual_ordinary_label_has_original_visibility l
  rcases ordinary with ⟨hp,hm⟩|⟨hm,hp⟩
  · obtain ⟨_,_,_,D,R⟩ := H.original_future_horizon_smooth_physical_rigidity hp (future hm)
    exact D.actualS1_the_same_ordinary_face_and_spacelike_finite_section_pay_one_full_connected_half_room
      R K ρ Sρ zρ real space Good good
  · obtain ⟨_,_,_,D,R⟩ := H.original_past_horizon_smooth_physical_rigidity hm (past hp)
    have room := D.actualS1_the_same_ordinary_face_and_spacelike_finite_section_pay_one_full_connected_half_room
      R K ρ Sρ zρ real space Good good
    rw [H.horizonTimeReverse_outside] at room
    exact room

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.actualS1_the_same_ordinary_face_and_spacelike_finite_section_pay_one_full_connected_half_room
#print axioms EMClassification.ClassificationInput.actualS1_each_ordinary_finite_label_returns_the_same_smooth_section_with_its_one_true_active_half_room
