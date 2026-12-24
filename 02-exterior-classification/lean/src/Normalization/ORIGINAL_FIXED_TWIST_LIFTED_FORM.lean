import TOD4_FIXED_CHART_ORIGINAL_TWIST_R3
import TOD4_SPATIAL_EXTERIOR_PULLBACK_R2
import TOD2_NORM_PHYSICAL_FRAME_TRACE_R5

/-! Lift the actual original fixed-orientation chart identity
dω=4(i_T F)∧(i_T *F) from axes to arbitrary tangent
directions. It depends on neither D∞ nor its global orientation. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
local notation "F" => SpaceTimeModel

def normCoordSectionForm (A : CoordOne) : SectionCovector F :=
  fun z=>∑i:Ix4,A z i • axisRead i

theorem norm_coord_section_form_read_axis (A : CoordOne) (z : F) (i : Ix4) :
    normCoordSectionForm A z (eAxis i)=A z i := by
  change (∑j:Ix4,A z j • axisRead j) (eAxis i)=_
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  have h (j : Ix4) : axisRead j (eAxis i)=(if j=i then 1 else 0) := rfl
  simp [h,mul_ite]

theorem norm_coord_section_form_diff (A : CoordOne) (z : F)
    (reg : ∀i,DifferentiableAt ℝ (fun y=>A y i) z) :
    DifferentiableAt ℝ (normCoordSectionForm A) z := by
  unfold normCoordSectionForm
  apply DifferentiableAt.fun_sum
  intro i _
  exact (reg i).smul_const (axisRead i)

theorem norm_coord_section_dOne_read_axis (A : CoordOne) (z : F) (i j : Ix4)
    (reg : ∀i,DifferentiableAt ℝ (fun y=>A y i) z) :
    sectionExteriorAt (normCoordSectionForm A) z (eAxis i) (eAxis j)=dOne A z i j := by
  let C := normCoordSectionForm A
  have div (a b : Ix4) : fderiv ℝ C z (eAxis a) (eAxis b)=chartPartial (fun y=>A y b) z a := by
    let obs := ContinuousLinearMap.apply ℝ ℝ (eAxis b)
    have h := obs.hasFDerivAt.comp z (norm_coord_section_form_diff A z reg).hasFDerivAt
    have hf : (obs ∘ C)=(fun y=>A y b) := funext (fun y=>norm_coord_section_form_read_axis A y b)
    rw [hf] at h
    exact (congrArg (fun L:F→L[ℝ]ℝ=>L (eAxis a)) h.fderiv).symm
  change fderiv ℝ C z (eAxis i) (eAxis j)-fderiv ℝ C z (eAxis j) (eAxis i)=_
  rw [div i j,div j i]
  rfl

theorem norm_real_chart_bilinear_eq_from_axes (P Q : ChartBilinear)
    (ax : ∀i j,P (eAxis i) (eAxis j)=Q (eAxis i) (eAxis j)) :
    P=Q := by
  ext u v
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  simp_rw [ax]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_fixed_sign_twist_as_section_forms
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z : F)
    (hz : z∈(extChartAt STModel p).target) (s : ℝ) (hs : s=1∨s= -1) :
    let g := coordTensor H.g p
    let V := writtenGenerator H.flow p
    let X := fun y a=>V y a
    let f := coordTensor H.F p
    let gF := writtenFixedHodge g f s
    let dT := writtenFixedHodge g (writtenKillingTwo g V) s
    let w := normCoordSectionForm (contractTwo X dT)
    let A := normCoordSectionForm (contractTwo X f)
    let B := normCoordSectionForm (contractTwo X gF)
    DifferentiableAt ℝ w z ∧
      ∀u v,sectionExteriorAt w z u v=4*(A z u*B z v-A z v*B z u) := by
  intro g V X f gF dT w A B
  have hK := actualOriginalKillingTwo_metricJet H p z hz
  have hD : MetricJetAt dT z := writtenFixedHodge_metricJet H.g (writtenKillingTwo g V)
    H.g_smooth H.lorentz p z hz s hK
  have vreg (i : Ix4) : DifferentiableAt ℝ (fun y=>X y i) z :=
    (axisRead i).differentiableAt.comp z ((H.norm_original_true_written_killing p hz).1.differentiableAt (by decide))
  have wreg (i : Ix4) : DifferentiableAt ℝ (fun y=>contractTwo X dT y i) z := by
    unfold contractTwo
    apply DifferentiableAt.fun_sum
    intro a _
    exact (vreg a).mul (hD a i)
  let P : ChartBilinear := (4:ℝ) • ((A z).smulRight (B z)-(B z).smulRight (A z))
  have Xa (i j : Ix4) : P (eAxis i) (eAxis j)=dOne (contractTwo X dT) z i j := by
    have hh := actualWrittenTwist_d_same_Maxwell_fixed_sign H p z hz s hs i j
    change 4*(A z (eAxis i)*B z (eAxis j)-B z (eAxis i)*A z (eAxis j))=_
    have h₁ (k : Ix4) : A z (eAxis k)=contractTwo X f z k := norm_coord_section_form_read_axis _ _ _
    have h₂ (k : Ix4) : B z (eAxis k)=contractTwo X gF z k := norm_coord_section_form_read_axis _ _ _
    rw [h₁ i,h₁ j,h₂ i,h₂ j]
    rw [mul_comm (contractTwo X gF z i)]
    exact hh.symm
  have hW : sectionExteriorAt w z=P := norm_real_chart_bilinear_eq_from_axes _ _ (fun i j=>
    (norm_coord_section_dOne_read_axis (contractTwo X dT) z i j wreg).trans (Xa i j).symm)
  refine ⟨norm_coord_section_form_diff (contractTwo X dT) z wreg,fun u v=>?_⟩
  rw [hW]
  change 4*(A z u*B z v-B z u*A z v)=_
  ring

end
end EMClassification
#print axioms EMClassification.norm_coord_section_dOne_read_axis
#print axioms EMClassification.ClassificationInput.norm_actual_fixed_sign_twist_as_section_forms

