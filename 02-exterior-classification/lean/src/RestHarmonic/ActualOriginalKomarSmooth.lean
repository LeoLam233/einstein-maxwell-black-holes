import integration_tod3.StationaryActualBoxCorrectedClosure
import integration_tod3.RecoveryActualGlobalDevelopingMap

/-! The original corrected Komar form has actual C-infinity
coefficients on the exterior. No C-infinity extension of the
exterior orientation across the horizon is invoked. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 Recovery Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem rest_mass_actual_written_flow_smooth_at_stationary_origin
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : SpaceTimeModel)
    (hx : x∈(extChartAt STModel p).target) :
    ContDiffAt ℝ ∞ (chartWrittenFlow H.flow p) ((0:ℝ),x) := by
  let e := extChartAt STModel p
  let Ψ : ℝ×SpaceTimeModel→M := fun a=>H.flow.eval a.1 (e.symm a.2)
  let B : Set (ℝ×SpaceTimeModel) := univ ×ˢ e.target
  let U : Set (ℝ×SpaceTimeModel) := B ∩ Ψ ⁻¹' e.source
  have Bopen : IsOpen B := isOpen_univ.prod (isOpen_extChartAt_target p)
  have ΨC : ContinuousOn Ψ B := by
    have E : ContinuousOn (fun a : ℝ×SpaceTimeModel=>e.symm a.2) B :=
      (continuousOn_extChartAt_symm p).comp continuous_snd.continuousOn (fun _ h=>h.2)
    exact H.flow_smooth.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk E)
  have Uopen : IsOpen U := ΨC.isOpen_inter_preimage Bopen (isOpen_extChartAt_source p)
  have X : ((0:ℝ),x)∈U := by
    refine ⟨⟨mem_univ _,hx⟩,?_⟩
    change H.flow.eval 0 (e.symm x)∈e.source
    rw [H.flow.zero]
    exact e.map_target hx
  have F : ContMDiffOn 𝓘(ℝ,ℝ×SpaceTimeModel) RModel ∞ (fun a : ℝ×SpaceTimeModel=>a.1) U :=
    contMDiffOn_iff_contDiffOn.mpr contDiff_fst.contDiffOn
  have G : ContMDiffOn 𝓘(ℝ,ℝ×SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) ∞
      (fun a : ℝ×SpaceTimeModel=>a.2) U := contMDiffOn_iff_contDiffOn.mpr contDiff_snd.contDiffOn
  have IC : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) STModel ∞ e.symm e.target := contMDiffOn_extChartAt_symm p
  have TC : ContMDiffOn 𝓘(ℝ,ℝ×SpaceTimeModel) (RModel.prod STModel) ∞
      (fun a : ℝ×SpaceTimeModel=>(a.1,e.symm a.2)) U := F.prodMk (IC.comp G (fun _ ha=>ha.1.2))
  have sflow : ContMDiffOn (RModel.prod STModel) STModel ∞
      (fun a : ℝ×M=>H.flow.eval a.1 a.2) univ := H.flow_smooth.contMDiffOn
  have HC : ContMDiffOn 𝓘(ℝ,ℝ×SpaceTimeModel) STModel ∞ Ψ U :=
    sflow.comp TC (fun _ _=>mem_univ _)
  have EC : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞
        (extChartAt STModel p) (chartAt SpaceTimeModel p).source)
  have c : ContDiffOn ℝ ∞ (chartWrittenFlow H.flow p) U :=
    contMDiffOn_iff_contDiffOn.mp (EC.comp HC (fun _ ha=>ha.2))
  exact c.contDiffAt (Uopen.mem_nhds X)

theorem rest_mass_actual_original_Killing_generator_smooth
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) :
    ContDiffOn ℝ ∞ (writtenGenerator H.flow p) (extChartAt STModel p).target := by
  intro x hx
  have F := (rest_mass_actual_written_flow_smooth_at_stationary_origin H p x hx).fderiv_right
    (m:=(∞ : ℕ∞ω)) (by simp)
  have P : ContDiffAt ℝ ∞ (fun y : SpaceTimeModel=>((0:ℝ),y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ((F.comp x P).clm_apply contDiffAt_const).contDiffWithinAt

theorem rest_mass_actual_hodge_native_slots_smooth
    (U : Set SpaceTimeModel) (g B : Cov2) (hG : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U)
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U)
    (hD : ∀ z∈U,(g z).det<0) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun z=>hodgeTwo g B z i j) U := by
  have D : ContDiffOn ℝ ∞ (fun z=>Real.sqrt (-(g z).det) / 2) U :=
    (((actualMatrix_det_contDiffOn U g hG).neg).sqrt (fun z hz=>neg_ne_zero.mpr (hD z hz).ne)).div_const _
  have A (a b : Ix4) : ContDiffOn ℝ ∞ (fun z=>raiseTwo g B z a b) U := by
    unfold raiseTwo
    apply ContDiffOn.sum
    intro c _
    apply ContDiffOn.sum
    intro d _
    exact ((actualMatrix_inverse_coefficient_contDiffOn U g hG (fun z hz=>(hD z hz).ne) a c).mul
      (actualMatrix_inverse_coefficient_contDiffOn U g hG (fun z hz=>(hD z hz).ne) b d)).mul (hB c d)
  unfold hodgeTwo
  apply D.mul
  apply ContDiffOn.sum
  intro a _
  apply ContDiffOn.sum
  intro b _
  exact contDiffOn_const.mul (A a b)

theorem rest_mass_actual_original_oriented_dual_smooth
    {D : Set M} (Do : IsOpen D) (o : ActualOrientationOn D) (g B : MetricField M)
    (hLor : LorentzSignature g) (hG : SmoothTwoTensor g) (p : M)
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun z=>coordTensor B p z i j)
      ((extChartAt STModel p).target ∩ (extChartAt STModel p).symm ⁻¹' D))
    (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun z=>coordTensor (actualOrientedDual o g B) p z i j)
      ((extChartAt STModel p).target ∩ (extChartAt STModel p).symm ⁻¹' D) := by
  let e := extChartAt STModel p
  let U := e.target ∩ e.symm ⁻¹' D
  have O : IsOpen U := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) Do
  have hc := rest_mass_actual_hodge_native_slots_smooth U (coordTensor g p) (coordTensor B p)
    (fun a b=>(actualWrittenMetric_coefficient_contDiffOn g hG p a b).mono inter_subset_left)
    hB (fun z hz=>actualWritten_lorentz_det_negative g hLor p hz.1) i j
  intro x hx
  have E : (fun z=>coordTensor (actualOrientedDual o g B) p z i j)=ᶠ[𝓝 x]
      (fun z=>o.sign p x*hodgeTwo (coordTensor g p) (coordTensor B p) z i j) := by
    filter_upwards [O.mem_nhds hx,orientationSign_germ Do o p x hx.1 hx.2] with z hz hs
    rw [actualOrientedDual_chart_receipt o g B hLor p z hz.1 hz.2 i j]
    change o.sign p z=o.sign p x at hs
    rw [hs]
  exact ((contDiffAt_const.mul ((hc x hx).contDiffAt (O.mem_nhds hx))).congr_of_eventuallyEq E).contDiffWithinAt

#print axioms rest_mass_actual_written_flow_smooth_at_stationary_origin
#print axioms rest_mass_actual_original_Killing_generator_smooth
#print axioms rest_mass_actual_hodge_native_slots_smooth
#print axioms rest_mass_actual_original_oriented_dual_smooth
end
end EMClassification.Tod3.RestHarmonic
