import TOD2_CORNER_GNC_ACTUAL_INITIAL_METRIC_SHEET_FILTRATION_R4
import TOD2_CORNER_GNC_ACTUAL_ORIGINAL_ALL_PERIODIC_JETS_STEP_R4
import TOD2_CORNER_GNC_ACTUAL_CHRISTOFFEL_TOP_SUPPORT_FROM_SAME_G

/-! True n=0 of the original GNC induction. The normal connection
is the actual Christoffel covector, not independent data. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1900000 in
theorem gnc_actual_original_Gaussian_EinsteinMaxwell_zeroth_stage
    (O:Set SpaceTimeModel) (o:IsOpen O) (κ:ℝ)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:Cov2) (Z:SpaceTimeModel→Two)
    (S_f:ContDiffOn ℝ ∞ f₁ O) (S₂:ContDiffOn ℝ ∞ h₂ O) (S₃:ContDiffOn ℝ ∞ h₃ O)
    (Sp:ContDiffOn ℝ ∞ p O) (Sq:ContDiffOn ℝ ∞ q O) (Ss:ContDiffOn ℝ ∞ s O)
    (sameZ:Z=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F)
    (FP:∀z∈O,∀i j:Ix4,F z j i= -F z i j)
    (Zsk:∀z∈O,skew (Z z)) (Pp:∀z∈O,0<p z)
    (Dp:∀z∈O,0<gncScreenDet (p z) (q z) (s z))
    (ZD:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>Z z i j) O)
    (closed:∀z∈O,dTwo (dChartTwo Z z)=0)
    (X0:∀z∈O,axisRead 1 z=0→∀i:Fin 2,Z z 0 (gncOriginalScreenAxis i)=0) :
    let f:=fun z=> -2*κ+axisRead 1 z*f₁ z
    let g:=gncActualRadialMetric f h₂ h₃ p q s
    let η:=fun i z=>christoffel g z 0 i 0
    (∀z∈O,(g z).det<0) →
    (∀z∈O,axisRead 1 z=0→∀i j:Ix4,gncScreenSlot i→gncScreenSlot j→christoffel g z 1 i j=0) →
    (∀z∈O,axisRead 1 z=0→∀i:Ix4,gncScreenSlot i→chartPartial (η i) z 0-chartPartial (η 0) z i=0) →
    GNCActualJointOriginalFlat O 0 f₁ h₂ h₃ p q s Z := by
  intro f g η Neg TG Curl
  have Fs : ContDiffOn ℝ ∞ f O := contDiffOn_const.add (((axisRead 1).contDiff.contDiffOn).mul S_f)
  have Gs (i j:Ix4) : ContDiffOn ℝ ∞ (fun z=>g z i j) O := by
    have RF := ((axisRead 1).contDiff.contDiffOn).mul Fs
    have RH₂ := ((axisRead 1).contDiff.contDiffOn).mul S₂
    have RH₃ := ((axisRead 1).contDiff.contDiffOn).mul S₃
    fin_cases i <;> fin_cases j <;>
      first | exact RF | exact RH₂ | exact RH₃ | exact Sp | exact Sq | exact Ss | exact contDiffOn_const
  have H₂ (z:SpaceTimeModel) (X:z∈O) : DifferentiableAt ℝ h₂ z :=
    ((S₂ z X).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  have H₃ (z:SpaceTimeModel) (X:z∈O) : DifferentiableAt ℝ h₃ z :=
    ((S₃ z X).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  have Hf (z:SpaceTimeModel) (X:z∈O) : DifferentiableAt ℝ f z :=
    ((Fs z X).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  have ηS (i:Ix4) (z:SpaceTimeModel) (X:z∈O) : DifferentiableAt ℝ (η i) z :=
    (((gnc_actual_same_Christoffel_smooth_on g O o Gs Neg 0 i 0) z X).contDiffAt
      (o.mem_nhds X)).differentiableAt (by simp)
  have η0 (z:SpaceTimeModel) (X:z∈O) (R:axisRead 1 z=0) : η 0 z=κ := by
    have C := (gnc_original_sheet_reads_nonaffinity_and_normal_connection f h₂ h₃ p q s z R
      (Hf z X) (H₂ z X) (H₃ z X) (Dp z X).ne').1
    change η 0 z= -f z/2 at C
    rw [C]
    simp [f,R]
  have HH₂ (z:SpaceTimeModel) (X:z∈O) (R:axisRead 1 z=0) : h₂ z= -2*η 2 z := by
    have C := (gnc_original_sheet_reads_nonaffinity_and_normal_connection f h₂ h₃ p q s z R
      (Hf z X) (H₂ z X) (H₃ z X) (Dp z X).ne').2.1
    change η 2 z= -h₂ z/2 at C
    linarith only [C]
  have HH₃ (z:SpaceTimeModel) (X:z∈O) (R:axisRead 1 z=0) : h₃ z= -2*η 3 z := by
    have C := (gnc_original_sheet_reads_nonaffinity_and_normal_connection f h₂ h₃ p q s z R
      (Hf z X) (H₂ z X) (H₃ z X) (Dp z X).ne').2.2
    change η 3 z= -h₃ z/2 at C
    linarith only [C]
  have HS₂ := gnc_actual_same_sheet_normal_connection_time_zero O o κ h₂ (η 0) (η 2)
    S₂ (ηS 0) (ηS 2) 2 (by decide) η0 HH₂ (fun z X R=>Curl z X R 2 (Or.inl rfl))
  have HS₃ := gnc_actual_same_sheet_normal_connection_time_zero O o κ h₃ (η 0) (η 3)
    S₃ (ηS 0) (ηS 3) 3 (by decide) η0 HH₃ (fun z X R=>Curl z X R 3 (Or.inr rfl))
  have G₁ (i j:Ix4) (I:gncScreenSlot i) (J:gncScreenSlot j) :
      gncActualTimeFlatOrder O 1 (fun z=>g z i j) := by
    refine gnc_actual_time_flat_first_order_of_same_sheet O _ (Gs i j) ?_
    intro z X R
    have V := gnc_actual_original_sheet_angular_Gamma_radial_is_screen_time f h₂ h₃ p q s z R (Dp z X).ne'
      (H₂ z X) (H₃ z X) i j I J
    change christoffel g z 1 i j= -(gncActualTimePartial (fun y=>g y i j) z)/2 at V
    linarith only [V,TG z X R i j I J]
  have P1 : gncActualTimeFlatOrder O 1 p := G₁ 2 2 (Or.inl rfl) (Or.inl rfl)
  have Q1 : gncActualTimeFlatOrder O 1 q := G₁ 2 3 (Or.inl rfl) (Or.inr rfl)
  have S1 : gncActualTimeFlatOrder O 1 s := G₁ 3 3 (Or.inr rfl) (Or.inr rfl)
  obtain ⟨J0,X1,B1⟩ := gnc_actual_original_initial_Maxwell_screen_from_same_closed_null_sheet Z O o
    ZD Zsk closed X0
  have H0 (u:SpaceTimeModel→ℝ) (A:gncActualTimeFlatOrder O 1 u) : gncActualTimeFlatOrder O 0 u :=
    gnc_actual_time_flat_zero_order_of_smooth O _ A.1
  have E1 := gnc_actual_last_Maxwell_E_recovers_any_order_from_same_physical_screen O o 0 κ
    f₁ h₂ h₃ p q s F Z sameZ FP Zsk Pp Dp (H0 _ HS₂) (H0 _ HS₃) P1 Q1 S1 (J0 0) (J0 1) (B1 0 1)
  exact ⟨gnc_actual_time_flat_zero_order_of_smooth O f₁ S_f,HS₂,HS₃,P1,Q1,S1,J0,X1,B1,E1⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_original_Gaussian_EinsteinMaxwell_zeroth_stage

