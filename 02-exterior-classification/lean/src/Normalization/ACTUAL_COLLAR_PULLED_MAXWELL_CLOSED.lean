import TOD2_NORM_PHYSICAL_COLLAR_COMPLEX_PRIMITIVE
import TOD4_FIXED_CHART_MAXWELL_PRIMITIVES

/-! The two closed one-forms on the transverse collar are true
pullbacks of the same original Maxwell field and its same
fixed local dual, independently of the later global DOC choice. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped Manifold Topology ContDiff
noncomputable section
set_option maxRecDepth 4340
set_option maxHeartbeats 2300000
local notation "FModel" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_real_fixed_original_Maxwell_forms_closed
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (x : FModel)
    (hx : x∈(extChartAt STModel p).target) (s : ℝ) (hs : s=1∨s= -1) :
    let V := writtenGenerator H.flow p
    let F := coordTensor H.F p
    let G := writtenFixedHodge (coordTensor H.g p) F s
    let A : SectionCovector FModel := fun y=>chartB F y (V y)
    let B : SectionCovector FModel := fun y=>chartB G y (V y)
    (DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ B x) ∧
      (∀u v,sectionExteriorAt A x u v=0) ∧
      ∀u v,sectionExteriorAt B x u v=0 := by
  intro V F G A B
  let W := fun y a=>V y a
  have hF := actualMetricJetAt H.F H.F_smooth p x hx
  have hG := writtenFixedHodge_metricJet H.g F H.g_smooth H.lorentz p x hx s hF
  have dV : DifferentiableAt ℝ V x :=
    (H.norm_original_true_written_killing p hx).1.differentiableAt (by decide)
  have hd (i : Ix4) : DifferentiableAt ℝ (fun y=>W y i) x :=
    (axisRead i).differentiableAt.comp x dV
  have dA : DifferentiableAt ℝ A x := (chartB_metricJet_differentiableAt F x hF).clm_apply dV
  have dB : DifferentiableAt ℝ B x := (chartB_metricJet_differentiableAt G x hG).clm_apply dV
  have electric (i j : Ix4) : dOne (contractTwo W F) x i j=0 := by
    have hLie := (actualStationaryTensor_lieClosed H H.F H.field_stationary H.F_smooth p x hx).2
    exact actualMaxwell_electricContractionClosed H.g H.F H.equations H.F_alt H.F_smooth p x hx _ hd hLie i j
  have magnetic (i j : Ix4) : dOne (contractTwo W G) x i j=0 :=
    fixedWrittenFaraday_dual_contraction_closed H p x hx s hs i j
  have joint (Q : Cov2) (regQ : DifferentiableAt ℝ (fun y=>chartB Q y (V y)) x)
      (dQ : ∀i j,dOne (contractTwo W Q) x i j=0) :
      ∀u v,sectionExteriorAt (fun y=>chartB Q y (V y)) x u v=0 := by
    let C : SectionCovector FModel := fun y=>chartB Q y (V y)
    have hRead (i : Ix4) : (fun y=>C y (eAxis i))=(fun y=>contractTwo W Q y i) :=
      funext (fun y=>chartB_argRightAxis Q y (V y) i)
    have hcurl (i j : Ix4) :
        chartPartial (fun y=>C y (eAxis j)) x i=chartPartial (fun y=>C y (eAxis i)) x j := by
      rw [hRead j,hRead i]
      exact sub_eq_zero.mp (dQ i j)
    intro u v
    change fderiv ℝ C x u v-fderiv ℝ C x v u=0
    exact sub_eq_zero.mpr (chart_oneDerivative_symm C x regQ hcurl u v)
  exact ⟨⟨dA,dB⟩,joint F dA electric,joint G dB magnetic⟩

theorem ClassificationInput.norm_actual_Maxwell_collar_local_pullback_closed
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (J : NormTransverseCylinder→FModel) (x : NormTransverseCylinder)
    (hx : J x∈(extChartAt STModel p).target)
    (hJ : ContDiffAt ℝ 2 J x) (s : ℝ) (hs : s=1∨s= -1) :
    let V := writtenGenerator H.flow p
    let F := coordTensor H.F p
    let G := writtenFixedHodge (coordTensor H.g p) F s
    let A := sectionPullOne J (fun y=>chartB F y (V y))
    let B := sectionPullOne J (fun y=>chartB G y (V y))
    (DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ B x) ∧
      (∀u v,sectionExteriorAt A x u v=0) ∧
      ∀u v,sectionExteriorAt B x u v=0 := by
  intro V F G A B
  obtain ⟨⟨dA,dB⟩,a,b⟩ := H.norm_real_fixed_original_Maxwell_forms_closed p (J x) hx s hs
  have j : DifferentiableAt ℝ J x := hJ.differentiableAt (by decide)
  have dJ := (hJ.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  refine ⟨⟨(dA.comp x j).clm_comp dJ,(dB.comp x j).clm_comp dJ⟩,fun u v=>?_,fun u v=>?_⟩
  · change sectionExteriorAt (sectionPullOne J (fun y=>chartB F y (V y))) x u v=0
    rw [sectionExteriorOne_pull _ _ _ _ _ hJ dA]
    exact a _ _
  · change sectionExteriorAt (sectionPullOne J (fun y=>chartB G y (V y))) x u v=0
    rw [sectionExteriorOne_pull _ _ _ _ _ hJ dB]
    exact b _ _

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_real_fixed_original_Maxwell_forms_closed
#print axioms EMClassification.ClassificationInput.norm_actual_Maxwell_collar_local_pullback_closed

