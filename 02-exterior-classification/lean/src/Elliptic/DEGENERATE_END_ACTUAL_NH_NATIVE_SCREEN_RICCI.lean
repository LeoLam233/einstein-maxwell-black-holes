import TOD4_DEGENERATE_END_ACTUAL_NH_NATIVE_AFFINE_TRACE_CANCELLATION
import TOD4_DEGENERATE_END_ACTUAL_NH_SHEET_TRUE_RICCI_PRODUCTS_R2

/-! Actual screen Ricci on the same written near-horizon GNC,
restricting only after differentiating its ordinary Christoffels. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHTrueRicciDerivativeTrace (g : Cov2) (x : SpaceTimeModel) (i j : Ix4) : ℝ :=
  (∑ k : Ix4,chartPartial (fun y=>christoffel g y k i j) x k)-
  (∑ k : Ix4,chartPartial (fun y=>christoffel g y k i k) x j)

theorem actualNH_true_ricci_derivatives_and_products
    (g : Cov2) (x : SpaceTimeModel) (i j : Ix4) :
    ricci g x i j=actualNHTrueRicciDerivativeTrace g x i j+
      actualNHConnectionRicciProducts (fun k i j=>christoffel g x k i j) i j := by
  unfold ricci actualNHTrueRicciDerivativeTrace actualNHConnectionRicciProducts
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]

def actualNHScreenDerivativeTrace
    (a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i j : Fin 2) : ℝ :=
  (∑ k : Fin 2,chartPartial (fun y=>actualNHScreenChristoffel a b c y k i j) x (actualNHScreenIx k))-
  (∑ k : Fin 2,chartPartial (fun y=>actualNHScreenChristoffel a b c y k i k) x (actualNHScreenIx j))

def actualNHNativeScreenRicci
    (a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i j : Fin 2) : ℝ :=
  actualNHScreenDerivativeTrace a b c x i j+actualNHScreenRicciProducts a b c x i j

theorem actualNH_true_ScreenRicciDerivativeTrace
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i j : Fin 2)
    (r : axisRead 1 x=0)
    (good : ∀ᶠ y in 𝓝 x,gncScreenDet (a y) (b y) (c y)≠0 ∧
      (∀ k,DifferentiableAt ℝ (actualNHScreenOneForm h₁ h₂ k) y) ∧
      (∀ k l,chartPartial (fun z=>actualNHScreenCov a b c z k l) y 0=0) ∧
      (∀ k l,chartPartial (fun z=>actualNHScreenCov a b c z k l) y 1=0))
    (DS : DifferentiableAt ℝ (fun y=>actualNHScreenSymmetricCovDerivative h₁ h₂ a b c y i j) x)
    (D : ∀ k : Ix4,DifferentiableAt ℝ (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c)
      y k (actualNHScreenIx i) k) x) :
    actualNHTrueRicciDerivativeTrace (actualNHTailMetric ellV h₁ h₂ a b c) x
      (actualNHScreenIx i) (actualNHScreenIx j)=
      actualNHScreenDerivativeTrace a b c x i j+
        actualNHScreenSymmetricCovDerivative h₁ h₂ a b c x i j := by
  let g := actualNHTailMetric ellV h₁ h₂ a b c
  let K := fun (k a₀ b₀ : Ix4) y=>christoffel g y k a₀ b₀
  let s := actualNHScreenIx
  have Y : K 0 (s i) (s j)=ᶠ[𝓝 x](fun _=>0) := good.mono (fun y Z=>
    actualNH_actual_upper_time_screen_is_zero_off_sheet ellV h₁ h₂ a b c y Z.1 i j (Z.2.2.2 i j))
  have Y' : chartPartial (K 0 (s i) (s j)) x 0=0 := by
    unfold chartPartial
    rw [Y.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,_root_.zero_apply]
  have R : chartPartial (K 1 (s i) (s j)) x 1=
      actualNHScreenSymmetricCovDerivative h₁ h₂ a b c x i j :=
    actualNH_horizon_radial_derivative_of_true_upper_radial_screen_connection
      ellV h₁ h₂ a b c x i j r good DS
  have A (k l m : Fin 2) (w : Ix4) :
      chartPartial (K (s k) (s l) (s m)) x w=
      chartPartial (fun y=>actualNHScreenChristoffel a b c y k l m) x w :=
    actualNH_screen_christoffel_derivatives_on_actual_chart ellV h₁ h₂ a b c x k l m w
      (good.mono (fun _ Z=>⟨Z.1,Z.2.2.2 l m⟩))
  have B : chartPartial (K 0 (s i) 0) x (s j)+chartPartial (K 1 (s i) 1) x (s j)=0 :=
    actualNH_actual_screen_time_radial_derivative_trace_zero ellV h₁ h₂ a b c x i (s j)
      (good.mono (fun _ Z=>⟨Z.1,Z.2.2.2⟩)) (D 0) (D 1)
  change ((∑ k : Ix4,chartPartial (K k (s i) (s j)) x k)-
      (∑ k : Ix4,chartPartial (K k (s i) k) x (s j)))=_
  unfold actualNHScreenDerivativeTrace
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  change (chartPartial (K 0 (s i) (s j)) x 0+chartPartial (K 1 (s i) (s j)) x 1+
      chartPartial (K (s 0) (s i) (s j)) x (s 0)+chartPartial (K (s 1) (s i) (s j)) x (s 1))-
    (chartPartial (K 0 (s i) 0) x (s j)+chartPartial (K 1 (s i) 1) x (s j)+
      chartPartial (K (s 0) (s i) (s 0)) x (s j)+chartPartial (K (s 1) (s i) (s 1)) x (s j))=_
  rw [Y',R,A 0 i j,A 1 i j,A 0 i 0,A 1 i 1,B,Fin.sum_univ_two,Fin.sum_univ_two]
  ring

theorem actualNH_true_screen_Ricci_on_same_sheet
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (i j : Fin 2)
    (r : axisRead 1 x=0)
    (good : ∀ᶠ y in 𝓝 x,gncScreenDet (a y) (b y) (c y)≠0 ∧
      (∀ k,DifferentiableAt ℝ (actualNHScreenOneForm h₁ h₂ k) y) ∧
      (∀ k l,chartPartial (fun z=>actualNHScreenCov a b c z k l) y 0=0) ∧
      (∀ k l,chartPartial (fun z=>actualNHScreenCov a b c z k l) y 1=0))
    (DL : DifferentiableAt ℝ ellV x)
    (DS : DifferentiableAt ℝ (fun y=>actualNHScreenSymmetricCovDerivative h₁ h₂ a b c y i j) x)
    (D : ∀ k : Ix4,DifferentiableAt ℝ (fun y=>christoffel (actualNHTailMetric ellV h₁ h₂ a b c)
      y k (actualNHScreenIx i) k) x) :
    ricci (actualNHTailMetric ellV h₁ h₂ a b c) x (actualNHScreenIx i) (actualNHScreenIx j)=
      actualNHNativeScreenRicci a b c x i j+
      actualNHScreenSymmetricCovDerivative h₁ h₂ a b c x i j-
        actualNHScreenOneForm h₁ h₂ i x*actualNHScreenOneForm h₁ h₂ j x/2 := by
  obtain ⟨bdet,DH,aT,aR⟩ := good.self_of_nhds
  have P := (actualNH_true_horizon_screen_and_radial_time_Ricci_products ellV h₁ h₂ a b c x
    r bdet DL (DH 0) (DH 1) (aT 0 0) (aT 0 1) (aT 1 1) (aR 0 0) (aR 0 1) (aR 1 1)).1 i j
  rw [actualNH_true_ricci_derivatives_and_products,
    actualNH_true_ScreenRicciDerivativeTrace ellV h₁ h₂ a b c x i j r good DS D,P]
  unfold actualNHNativeScreenRicci
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_true_ricci_derivatives_and_products
#print axioms EMClassification.Tod4.actualNH_true_ScreenRicciDerivativeTrace
#print axioms EMClassification.Tod4.actualNH_true_screen_Ricci_on_same_sheet
