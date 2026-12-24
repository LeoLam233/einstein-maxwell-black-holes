import TOD2_CORNER_GNC_ACTUAL_ORIGINAL_GAUSSIAN_JETS_BASE_R2

/-! Complete radial jet induction on the same original local GNC
fields. The only base inputs are the literal physical zero-order
initial stage, not an all-orders stationarity assertion. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1600000 in
theorem gnc_actual_original_Gaussian_EinsteinMaxwell_all_periodic_radial_orders
    (O:Set SpaceTimeModel) (o:IsOpen O) (κ P:ℝ) (P0:0<P)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:Cov2) (Z:SpaceTimeModel→Two)
    (S_f:ContDiffOn ℝ ∞ f₁ O) (S₂:ContDiffOn ℝ ∞ h₂ O) (S₃:ContDiffOn ℝ ∞ h₃ O)
    (Sp:ContDiffOn ℝ ∞ p O) (Sq:ContDiffOn ℝ ∞ q O) (Ss:ContDiffOn ℝ ∞ s O)
    (sameZ:Z=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F)
    (FP:∀z∈O,∀i j:Ix4,F z j i= -F z i j)
    (Zsk:∀z∈O,skew (Z z)) (Pp:∀z∈O,0<p z)
    (Dp:∀z∈O,0<gncScreenDet (p z) (q z) (s z))
    (allTime:∀x∈O,∀t:ℝ,x+t • eAxis 0∈O)
    (ZD:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>Z z i j) O)
    (closed:∀z∈O,dTwo (dChartTwo Z z)=0)
    (PZ:∀z∈O,Z (z+P • eAxis 0)=Z z)
    (X0:∀z∈O,axisRead 1 z=0→∀i:Fin 2,Z z 0 (gncOriginalScreenAxis i)=0) :
    let g:=gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f₁ z) h₂ h₃ p q s
    let η:=fun i z=>christoffel g z 0 i 0
    (∀z∈O,g (z+P • eAxis 0)=g z) →
    (∀z∈O,(g z).det<0) →
    (∀z∈O,∀i j:Ix4,ricci g z i j=2*emStress g F z i j) →
    (∀z∈O,axisRead 1 z=0→∀i j:Ix4,gncScreenSlot i→gncScreenSlot j→christoffel g z 1 i j=0) →
    (∀z∈O,axisRead 1 z=0→∀i:Ix4,gncScreenSlot i→chartPartial (η i) z 0-chartPartial (η 0) z i=0) →
    ∀ n:ℕ,GNCActualJointOriginalFlat O n f₁ h₂ h₃ p q s Z := by
  intro g η PG Neg EM TG Curl n
  have D (z:SpaceTimeModel) (X:z∈O) (i j:Ix4) : DifferentiableAt ℝ (fun w=>Z w i j) z :=
    (((ZD i j) z X).contDiffAt (o.mem_nhds X)).differentiableAt (by simp)
  induction n with
  | zero =>
      exact gnc_actual_original_Gaussian_EinsteinMaxwell_zeroth_stage O o κ f₁ h₂ h₃ p q s F Z
        S_f S₂ S₃ Sp Sq Ss sameZ FP Zsk Pp Dp ZD closed X0 Neg TG Curl
  | succ n hj =>
      exact gnc_actual_original_Gaussian_EinsteinMaxwell_periodic_joint_step O o n κ P P0 f₁ h₂ h₃
        p q s F Z sameZ FP Zsk Pp Dp allTime D closed PZ X0 hj PG Neg EM

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_original_Gaussian_EinsteinMaxwell_all_periodic_radial_orders

