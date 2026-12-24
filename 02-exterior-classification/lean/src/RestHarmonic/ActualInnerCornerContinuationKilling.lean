import integration_tod3.RestActualInnerOriginalCornerKillingLapse
import TOD4_ACTUAL_MAXWELL_CLOSED_R3
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_SPATIAL_READBACK_R3

/-! A corner needs only the first jets continued from the chosen genuine
physical side. No differentiability of the original nonsmooth frontier
height across the unused opposite side is assumed. Derive the Killing
orthogonality at smooth true points and take the same one-sided limit. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Metric Tod4
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem rest_mass_actual_written_stationary_generator_continuous_at
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z : SpaceTimeModel)
    (hz : z∈(extChartAt STModel p).target) :
    ContinuousAt (writtenGenerator H.flow p) z := by
  let B := chartWrittenFlow H.flow p
  have C : ContDiffAt ℝ 2 B ((0:ℝ),z) := actualWrittenFlow_contDiffAt_two H p z hz
  have D : ContinuousAt (fderiv ℝ B) ((0:ℝ),z) := (C.fderiv_right (m:=1) (by decide)).continuousAt
  have K : ContinuousAt (fun y : SpaceTimeModel=>((0:ℝ),y)) z :=
    continuousAt_const.prodMk continuousAt_id
  exact (D.comp K).clm_apply continuousAt_const

theorem rest_mass_actual_written_Killing_tangent_at_real_height
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (A : Set M) (invariant : ∀ t x,x∈A→H.flow.eval t x∈A)
    (L : (ℝ×SpaceModel)≃L[ℝ] SpaceTimeModel) (b : SpaceModel→ℝ)
    (x : SpaceModel) (bx : DifferentiableAt ℝ b x)
    (read : ∀ᶠ a in 𝓝 (b x,x),
      let e := extChartAt STModel p
      e.symm (e p+L a)∈A→ a.1=b a.2)
    (zT : extChartAt STModel p p+L (b x,x)∈(extChartAt STModel p).target)
    (hOn : (extChartAt STModel p).symm (extChartAt STModel p p+L (b x,x))∈A) :
    originalCornerAmbientConormal L (fderiv ℝ b x)
      (writtenGenerator H.flow p (extChartAt STModel p p+L (b x,x)))=0 := by
  let e := extChartAt STModel p
  let z := e p+L (b x,x)
  let q := e.symm z
  let c := fun t : ℝ=>H.flow.eval t q
  let V := writtenGenerator H.flow p z
  let w := fun t : ℝ=>L.symm (e (c t)-e p)
  have hK := writtenTime_hasDerivAt_actualT H p z zT
  have Ktrue := writtenGenerator_eq_actual H p z zT
  have hF : HasDerivAt (fun t : ℝ=>e (c t)) V 0 := by
    unfold V
    rw [Ktrue]
    exact hK
  have wd : HasDerivAt w (L.symm V) 0 :=
    L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hF.sub_const (e p))
  have W0 : w 0=(b x,x) := by
    change L.symm (e (H.flow.eval 0 q)-e p)=(b x,x)
    rw [H.flow.zero,show e q=z from e.right_inv zT]
    unfold z
    rw [add_comm,add_sub_cancel_right,L.symm_apply_apply]
  have wCont : Tendsto w (𝓝 0) (𝓝 (b x,x)) := W0 ▸ wd.continuousAt.tendsto
  have cC : Continuous c := H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have c0S : c 0∈e.source := by
    change H.flow.eval 0 q∈e.source
    rw [H.flow.zero]
    exact e.map_target zT
  have CS : ∀ᶠ t in 𝓝 (0:ℝ),c t∈e.source :=
    cC.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds c0S)
  have eq : ∀ᶠ t in 𝓝 (0:ℝ),(w t).1=b (w t).2 := by
    filter_upwards [wCont.eventually read,CS] with t ht hs
    have C : e.symm (e p+L (w t))=c t := by
      unfold w
      rw [L.apply_symm_apply,add_comm (e p),sub_add_cancel,e.left_inv hs]
    change e.symm (e p+L (w t))∈A→_ at ht
    exact ht (C.symm ▸ invariant t q hOn)
  have B : HasFDerivAt b (fderiv ℝ b x) (w 0).2 := by rw [W0]; exact bx.hasFDerivAt
  have q' : HasDerivAt (fun t=>(w t).1) (L.symm V).1 0 := wd.fst
  have t' : HasDerivAt (fun t=>(w t).2) (L.symm V).2 0 := wd.snd
  have final := (B.comp_hasDerivAt 0 t').congr_of_eventuallyEq eq
  exact sub_eq_zero.mpr (q'.unique final)

theorem rest_mass_actual_corner_up_down_values_in_same_physical_jet_window
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} (D : H.OriginalOneSideCornerJetBox p)
    (x : SpaceModel) (hx : x∈D.physicalSpatialJetWindow) :
    D.upperSpatialContinuation x=D.bPlus x ∧ D.lowerSpatialContinuation x=D.bMinus x := by
  obtain ⟨⟨_,p₁⟩,⟨_,p₂⟩⟩ := D.physical_spatial_jet_window_matches_both_original_jets x hx
  let R := originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  let A := originalCornerVerticalAffine D.axis
  have J : A (R x)=x := original_corner_vertical_true_right_inverse_reads_same_spatial D.axis D.unit_axis x
  constructor
  · unfold ClassificationInput.OriginalOneSideCornerJetBox.upperSpatialContinuation
    rw [p₁]
    change D.bPlus (A (R x))=D.bPlus x
    rw [J]
  · unfold ClassificationInput.OriginalOneSideCornerJetBox.lowerSpatialContinuation
    rw [p₂]
    change D.bMinus (A (R x))=D.bMinus x
    rw [J]

theorem rest_mass_actual_same_corner_continued_normal_annihilates_original_T
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} (D : H.OriginalOneSideCornerJetBox p) :
    let K := writtenGenerator H.flow p (extChartAt STModel p p)
    originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0) K=0 ∧
    originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0) K=0 := by
  intro K
  let e := extChartAt STModel p
  let U := D.physicalSpatialJetWindow
  have Uo : IsOpen U := D.physical_spatial_jet_window_actual_open
  let _ : NeBot (𝓝[U] (0:SpaceModel)) :=
    mem_closure_iff_nhdsWithin_neBot.mp D.zero_mem_closure_physical_spatial_jet_window
  let V := writtenGenerator H.flow p
  have K0 : ContinuousAt V (e p) := rest_mass_actual_written_stationary_generator_continuous_at H p (e p)
    (e.map_source (mem_extChartAt_source p))
  have one (b bh : SpaceModel→ℝ) (A : Set M)
      (invar : ∀ t x,x∈A→H.flow.eval t x∈A)
      (b0 : b 0=0) (bC : ContinuousAt b 0) (hc : ContDiffAt ℝ ∞ bh 0)
      (E : ∀ x∈U,bh x=b x) (hb : ∀ x∈U,DifferentiableAt ℝ b x)
      (B : ∀ x∈ball (0:SpaceModel) D.R,(b x,x)∈Ioo (-D.d) D.d×ˢball (0:SpaceModel) D.R)
      (Hread : ∀ s∈Ioo (-D.d) D.d×ˢball (0:SpaceModel) D.R,
        e.symm (e p+D.frame s)∈A↔s.1=b s.2) :
      originalCornerAmbientConormal D.frame (fderiv ℝ bh 0) K=0 := by
    let z := fun x=>e p+D.frame (b x,x)
    let F := fun x=>originalCornerAmbientConormal D.frame (fderiv ℝ bh x) (V (z x))
    have z0 : z 0=e p := by simp only [z,b0,←Prod.zero_eq_mk,map_zero,add_zero]
    have hZ : ContinuousAt z 0 := continuousAt_const.add
      (D.frame.continuous.continuousAt.comp (bC.prodMk continuousAt_id))
    have KC : ContinuousAt (V ∘ z) 0 := by
      apply ContinuousAt.comp _ hZ
      rwa [z0]
    have dc : ContinuousAt (fun x=>originalCornerAmbientConormal D.frame (fderiv ℝ bh x)) 0 :=
      (original_corner_ambient_conormal_as_continuous_affine D.frame).continuousAt.comp
        ((hc.fderiv_right (m:=∞) (by simp)).continuousAt)
    have FC : ContinuousAt F 0 := dc.clm_apply KC
    have Y : F=ᶠ[𝓝[U] (0:SpaceModel)](fun _=>0) := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds (0:SpaceModel) D.R_pos)]
        with x xU xB
      have eG : bh=ᶠ[𝓝 x]b := (Uo.eventually_mem xU).mono (fun y hy=>E y hy)
      have J : fderiv ℝ bh x=fderiv ℝ b x := eG.fderiv_eq
      have X := B x xB
      have nb : ∀ᶠ a in 𝓝 (b x,x),a∈Ioo (-D.d) D.d×ˢball (0:SpaceModel) D.R :=
        (isOpen_Ioo.prod isOpen_ball).mem_nhds X
      have R : ∀ᶠ a in 𝓝 (b x,x),e.symm (e p+D.frame a)∈A→a.1=b a.2 :=
        nb.mono (fun a ha=>(Hread a ha).mp)
      have pz : e.symm (e p+D.frame (b x,x))∈A := (Hread _ X).mpr rfl
      have H := rest_mass_actual_written_Killing_tangent_at_real_height H p A invar D.frame b x (hb x xU)
        R (D.chart X) pz
      change originalCornerAmbientConormal D.frame (fderiv ℝ bh x) (V (z x))=0
      rw [J]
      exact H
    have Z := tendsto_nhds_unique (FC.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' Y.symm)
    change originalCornerAmbientConormal D.frame (fderiv ℝ bh 0) (V (z 0))=0 at Z
    rwa [z0] at Z
  exact ⟨one D.bPlus D.upperSpatialContinuation H.HplusClosed
      (fun t x hx=>H.actual_Hplus_closed_stationary t hx) D.hp0 D.bpLip.continuous.continuousAt
      D.same_box_center_continuations_have_original_first_jet.1.1
      (fun x h=>(rest_mass_actual_corner_up_down_values_in_same_physical_jet_window D x h).1)
      (fun x h=>(D.physical_spatial_jet_window_matches_both_original_jets x h).1.1)
      (fun x h=>(D.heights x h).1) (fun s h=>(D.actual s h).2.1),
    one D.bMinus D.lowerSpatialContinuation H.HminusClosed
      (fun t x hx=>rest_mass_actual_past_chrono_frontier_preserved H t hx) D.hq0 D.bqLip.continuous.continuousAt
      D.same_box_center_continuations_have_original_first_jet.2.1
      (fun x h=>(rest_mass_actual_corner_up_down_values_in_same_physical_jet_window D x h).2)
      (fun x h=>(D.physical_spatial_jet_window_matches_both_original_jets x h).2.1)
      (fun x h=>(D.heights x h).2.1) (fun s h=>(D.actual s h).2.2)⟩

#print axioms rest_mass_actual_written_stationary_generator_continuous_at
#print axioms rest_mass_actual_written_Killing_tangent_at_real_height
#print axioms rest_mass_actual_corner_up_down_values_in_same_physical_jet_window
#print axioms rest_mass_actual_same_corner_continued_normal_annihilates_original_T
end
end EMClassification.Tod3.RestHarmonic
