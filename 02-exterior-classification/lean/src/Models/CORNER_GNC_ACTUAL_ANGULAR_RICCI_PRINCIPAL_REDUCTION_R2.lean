import TOD2_CORNER_GNC_ACTUAL_TRUE_RADIAL_GAMMA_VARIATION_R3
import TOD2_CORNER_GNC_ACTUAL_RICCI_TIME_VARIATION_R2

/-! The principal angular Ricci time derivative of the same GNC
metric. The exact top two connections are the preceding real
GNC formulas; the remaining trace, tangential and product
rows are retained for the Taylor order cancellation. -/
namespace EMClassification.WedgeEdge
open Set Filter
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open EMClassification.Tod3.ChartCovariance EMClassification.KNConverse
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def gncOriginalConnectionDot (g:Cov2) (x:SpaceTimeModel) (a i j:GIx) : ℝ :=
  chartPartial (fun z=>christoffel g z a i j) x 0

def gncAngularRemainingLinearRows (g:Cov2) (x:SpaceTimeModel) (i j:GIx) : ℝ :=
  chartPartial (fun z=>gncOriginalConnectionDot g z 2 i j) x 2+
  chartPartial (fun z=>gncOriginalConnectionDot g z 3 i j) x 3-
  ∑ k:GIx,chartPartial (fun z=>gncOriginalConnectionDot g z k i k) x j

def gncAngularRemainingProducts (g:Cov2) (x:SpaceTimeModel) (i j:GIx) : ℝ :=
  ∑ k:GIx,∑ l:GIx,
    (gncOriginalConnectionDot g x k k l*christoffel g x l i j+
      christoffel g x k k l*gncOriginalConnectionDot g x l i j-
        (gncOriginalConnectionDot g x k j l*christoffel g x l i k+
          christoffel g x k j l*gncOriginalConnectionDot g x l i k))

private theorem gnc_actual_chartPartial_congr_germ
    (u v:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (k:GIx)
    (H:u=ᶠ[𝓝 x] v) : chartPartial u x k=chartPartial v x k :=
  congrArg (fun W:SpaceTimeModel→L[ℝ]ℝ=>W (eAxis k)) H.fderiv_eq

theorem gnc_original_angular_Ricci_time_variation_lifts_actual_principal
    (g:Cov2) (x:SpaceTimeModel) (i j:GIx) (κ:ℝ) (Rest:SpaceTimeModel→ℝ)
    (Γ:∀ a b c:GIx,ContDiffAt ℝ 2 (fun z=>christoffel g z a b c) x)
    (P:ContDiffAt ℝ 2 (fun z=>chartPartial (fun y=>g y i j) z 0) x)
    (R:DifferentiableAt ℝ Rest x)
    (G0:∀ᶠ z in 𝓝 x,
      let p := fun y=>chartPartial (fun w=>g w i j) y 0
      gncOriginalConnectionDot g z 0 i j=(-1/2)*chartPartial p z 1)
    (G1:∀ᶠ z in 𝓝 x,
      let p := fun y=>chartPartial (fun w=>g w i j) y 0
      gncOriginalConnectionDot g z 1 i j=(-1/2)*
        (chartPartial p z 0+2*κ*axisRead 1 z*chartPartial p z 1)+Rest z/2) :
    let p := fun z=>chartPartial (fun y=>g y i j) z 0
    chartPartial (fun z=>ricci g z i j) x 0 =
      -chartPartial (fun z=>chartPartial p z 0) x 1-
      κ*chartPartial (fun z=>axisRead 1 z*chartPartial p z 1) x 1+
      chartPartial Rest x 1/2+
      gncAngularRemainingLinearRows g x i j+gncAngularRemainingProducts g x i j := by
  let p := fun z=>chartPartial (fun y=>g y i j) z 0
  let p0 := fun z=>chartPartial p z 0
  let p1 := fun z=>chartPartial p z 1
  let w := fun z=>axisRead 1 z*p1 z
  have DP : DifferentiableAt ℝ (fderiv ℝ p) x :=
    (P.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have D0 : DifferentiableAt ℝ p0 x :=
    (ContinuousLinearMap.apply ℝ ℝ (eAxis 0)).differentiableAt.comp x DP
  have D1 : DifferentiableAt ℝ p1 x :=
    (ContinuousLinearMap.apply ℝ ℝ (eAxis 1)).differentiableAt.comp x DP
  have Dw : DifferentiableAt ℝ w x := (axisRead 1).differentiableAt.mul D1
  have G0' : (fun z=>gncOriginalConnectionDot g z 0 i j)=ᶠ[𝓝 x](fun z=>(-1/2)*p1 z) := G0
  have L0 := gnc_actual_chartPartial_congr_germ _ _ x 0 G0'
  rw [kn_scaling_actual_chart_partial p1 x (-1/2) 0 D1] at L0
  have swap : chartPartial p1 x 0=chartPartial p0 x 1 :=
    actual_scalarChartPartial_second_symm p x P 0 1
  rw [swap] at L0
  have G1' : (fun z=>gncOriginalConnectionDot g z 1 i j)=ᶠ[𝓝 x]
      (fun z=>(-1/2)*(p0 z+(2*κ)*w z)+(1/2)*Rest z) := G1.mono fun z hz=>by
    dsimp only at hz
    change gncOriginalConnectionDot g z 1 i j=_ 
    rw [hz]
    unfold p0 w p1 p
    ring
  have L1 := gnc_actual_chartPartial_congr_germ _ _ x 1 G1'
  let U := fun z => (2*κ)*w z
  let V0 := fun z => p0 z+U z
  let W := fun z => (-1/2)*V0 z
  let X := fun z => (1/2)*Rest z
  have DU : DifferentiableAt ℝ U x := (differentiableAt_const _).mul Dw
  have DV : DifferentiableAt ℝ V0 x := D0.add DU
  have DW : DifferentiableAt ℝ W x := (differentiableAt_const _).mul DV
  have DX : DifferentiableAt ℝ X x := (differentiableAt_const _).mul R
  have K : chartPartial (fun z=>W z+X z) x 1=chartPartial W x 1+chartPartial X x 1 :=
    actual_written_partial_add W X x 1 DW DX
  change _=chartPartial (fun z=>W z+X z) x 1 at L1
  rw [K] at L1
  have KW : chartPartial W x 1=(-1/2)*chartPartial V0 x 1 :=
    kn_scaling_actual_chart_partial V0 x (-1/2) 1 DV
  have KX : chartPartial X x 1=(1/2)*chartPartial Rest x 1 :=
    kn_scaling_actual_chart_partial Rest x (1/2) 1 R
  have KV : chartPartial V0 x 1=chartPartial p0 x 1+chartPartial U x 1 :=
    actual_written_partial_add p0 U x 1 D0 DU
  have KU : chartPartial U x 1=(2*κ)*chartPartial w x 1 :=
    kn_scaling_actual_chart_partial w x (2*κ) 1 Dw
  rw [KW,KX,KV,KU] at L1
  have V := gnc_actual_Ricci_time_derivative_keeps_all_slots g x i j Γ
  change chartPartial (fun z=>ricci g z i j) x 0=
    ∑ k:GIx,(chartPartial (fun z=>gncOriginalConnectionDot g z k i j) x k-
      chartPartial (fun z=>gncOriginalConnectionDot g z k i k) x j+
      ∑ l:GIx,(gncOriginalConnectionDot g x k k l*christoffel g x l i j+
        christoffel g x k k l*gncOriginalConnectionDot g x l i j-
          (gncOriginalConnectionDot g x k j l*christoffel g x l i k+
            christoffel g x k j l*gncOriginalConnectionDot g x l i k))) at V
  change chartPartial (fun z=>ricci g z i j) x 0 =
    -chartPartial p0 x 1-κ*chartPartial w x 1+chartPartial Rest x 1/2+
      gncAngularRemainingLinearRows g x i j+gncAngularRemainingProducts g x i j
  rw [V]
  unfold gncAngularRemainingLinearRows gncAngularRemainingProducts
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Fin.sum_univ_four,L0,L1]
  ring

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_original_angular_Ricci_time_variation_lifts_actual_principal
