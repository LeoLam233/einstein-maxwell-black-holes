import TOD2_CORNER_GNC_ACTUAL_ORIGINAL_EINSTEIN_METRIC_ADVANCE_R3
import TOD2_CORNER_GNC_ACTUAL_LAST_MAXWELL_E_PHYSICAL_R3

/-! One complete C30R coupled induction on literal original GNC
radial jets. No higher Maxwell or stress bound is assumed at the
first unknown order. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

structure GNCActualJointOriginalFlat
    (O:Set SpaceTimeModel) (n:ℕ) (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ)
    (Z:SpaceTimeModel→Two) : Prop where
  f : gncActualTimeFlatOrder O n f₁
  h₂F : gncActualTimeFlatOrder O (n+1) h₂
  h₃F : gncActualTimeFlatOrder O (n+1) h₃
  pF : gncActualTimeFlatOrder O (n+1) p
  qF : gncActualTimeFlatOrder O (n+1) q
  sF : gncActualTimeFlatOrder O (n+1) s
  J : ∀i:Fin 2,gncActualComplexTimeFlatOrder O n (fun z=>Z z 1 (gncOriginalScreenAxis i))
  X : ∀i:Fin 2,gncActualComplexTimeFlatOrder O (n+1) (fun z=>Z z 0 (gncOriginalScreenAxis i))
  B : ∀i j:Fin 2,gncActualComplexTimeFlatOrder O (n+1)
    (fun z=>Z z (gncOriginalScreenAxis i) (gncOriginalScreenAxis j))
  E : gncActualComplexTimeFlatOrder O (n+1) (fun z=>Z z 0 1)

set_option maxHeartbeats 2200000 in
theorem gnc_actual_original_Gaussian_EinsteinMaxwell_periodic_joint_step
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ) (κ P:ℝ) (P0:0<P)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:Cov2) (Z:SpaceTimeModel→Two)
    (sameZ:Z=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F)
    (FP:∀z∈O,∀i j:Ix4,F z j i= -F z i j)
    (Zsk:∀z∈O,skew (Z z))
    (Pp:∀z∈O,0<p z) (Dp:∀z∈O,0<gncScreenDet (p z) (q z) (s z))
    (allTime:∀x∈O,∀t:ℝ,x+t • eAxis 0∈O)
    (ZD:∀z∈O,∀i j,DifferentiableAt ℝ (fun w=>Z w i j) z)
    (closed:∀z∈O,dTwo (dChartTwo Z z)=0)
    (PZ:∀z∈O,Z (z+P • eAxis 0)=Z z)
    (X0:∀z∈O,axisRead 1 z=0→∀i:Fin 2,Z z 0 (gncOriginalScreenAxis i)=0)
    (A:GNCActualJointOriginalFlat O n f₁ h₂ h₃ p q s Z) :
    let g:=gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f₁ z) h₂ h₃ p q s
    (∀z∈O,g (z+P • eAxis 0)=g z) →
    (∀z∈O,(g z).det<0) →
    (∀z∈O,∀i j:Ix4,ricci g z i j=2*emStress g F z i j) →
    GNCActualJointOriginalFlat O (n+1) f₁ h₂ h₃ p q s Z := by
  intro g PG Neg EM
  have Bs (i:Fin 2) (j:Ix4) (J:j=2∨j=3) :
      gncActualComplexTimeFlatOrder O (n+1) (fun z=>Z z j (gncOriginalScreenAxis i)) := by
    rcases J with rfl|rfl
    · exact A.B 0 i
    · exact A.B 1 i
  have J0 (x:SpaceTimeModel) (X:x∈O) (R:axisRead 1 x=0) :
      gncActualComplexDotJet n (fun z i=>Z z 1 (gncOriginalScreenAxis i)) x=0 := by
    have R' (t:ℝ) : axisRead 1 (x+t • eAxis 0)=0 := by
      have V : axisRead 1 (eAxis 0)=0 := by simp [axisRead,eAxis]
      rw [map_add,map_smul,V,smul_zero,add_zero,R]
    exact (gnc_original_actual_periodic_Maxwell_same_physical_first_unknown O o n P κ P0 f₁ h₂ h₃ p q s F
      Z sameZ FP Pp Dp Zsk ZD closed PZ A.f A.h₂F A.h₃F A.pF A.qF A.sF A.X A.J Bs A.E
      X0 x (allTime x X) R').1
  obtain ⟨J1,X2,B2⟩ := gnc_actual_same_closed_Maxwell_screen_advance Z O o n Zsk ZD closed A.X A.J A.B A.E J0
  have short (u:SpaceTimeModel→ℂ) (H:gncActualComplexTimeFlatOrder O (n+2) u) :
      gncActualComplexTimeFlatOrder O (n+1) u :=
    ⟨gnc_actual_time_flat_weakens _ O (n+1) (n+2) (Nat.le_succ _) H.1,
      gnc_actual_time_flat_weakens _ O (n+1) (n+2) (Nat.le_succ _) H.2⟩
  have Zt := gnc_actual_complex_time_flat_from_same_skew_table Z O o (n+1) Zsk A.E
    (short _ (X2 0)) (short _ (X2 1)) (J1 0) (J1 1) (short _ (B2 0 1))
  have Ft := gnc_actual_same_physical_real_Faraday_from_complex_flat O (n+1) κ f₁ h₂ h₃ p q s F Z sameZ Zt
  obtain ⟨fN,h₂N,h₃N,pN,qN,sN⟩ :=
    gnc_actual_original_Einstein_advances_joint_radial_and_screen_metric O o n κ P P0 f₁ h₂ h₃ p q s F
      A.f A.h₂F A.h₃F A.pF A.qF A.sF (fun z Zr=>(Dp z Zr).ne') allTime Ft PG Neg EM
  have E2 := gnc_actual_last_Maxwell_E_recovers_full_order_from_same_physical_screen O o n κ f₁ h₂ h₃ p q s F
    Z sameZ FP Zsk Pp Dp A.h₂F A.h₃F pN qN sN (J1 0) (J1 1) (B2 0 1)
  exact ⟨fN,h₂N,h₃N,pN,qN,sN,J1,X2,B2,E2⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_original_Gaussian_EinsteinMaxwell_periodic_joint_step

