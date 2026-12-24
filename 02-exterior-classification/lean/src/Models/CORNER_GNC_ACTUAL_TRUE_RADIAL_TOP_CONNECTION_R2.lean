import TOD2_CORNER_GNC_ACTUAL_CONNECTION_RADIAL_PRINCIPAL_R2
import TOD2_CORNER_GNC_ACTUAL_TOP_WORD_PRODUCT_LINEAR
import TOD2_CORNER_GNC_ACTUAL_SHEET_LEADING_CONNECTION_SUPPORT_R3

/-! Actual transverse coefficients of ∂vΓ on the same GNC sheet.
The only possibly nonzero slots are the two exceptional rows of
the original Einstein calculation. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci EMClassification.ConverseGlue
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def gncActualRadialSelector (P:Cov2) (k c d:Ix4) (z:SpaceTimeModel) : ℝ :=
  if k=1 then chartPartial (fun y=>P y c d) z 1 else 0

theorem gnc_actual_radial_selector_carries_order
    (P:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (F:∀ c d:Ix4,ContDiffOn ℝ ∞ (fun z=>P z c d) O)
    (A:∀ c d:Ix4,gncRealSheetVanishBelow O (fun z=>P z c d) (n+1))
    (k c d:Ix4) :
    ContDiffOn ℝ ∞ (gncActualRadialSelector P k c d) O ∧
    gncRealSheetVanishBelow O (gncActualRadialSelector P k c d) n ∧
    ∀x:SpaceTimeModel,gncActualRealRadialWord n (gncActualRadialSelector P k c d) x=
      if k=1 then gncActualRealRadialWord (n+1) (fun z=>P z c d) x else 0 := by
  by_cases K:k=1
  · rw [show gncActualRadialSelector P k c d=(fun z=>chartPartial (fun y=>P y c d) z 1) from by
      funext z; simp [gncActualRadialSelector,K]]
    simp only [ite_eq_left K]
    refine ⟨gnc_actual_smooth_partial_on_open _ O o (F c d) 1,
      gnc_actual_real_sheet_radial_derivative_costs_one_order _ O n (A c d),?_⟩
    intro x
    rw [gnc_actual_radial_word_succ_eq_commuted_derivative]
  · rw [show gncActualRadialSelector P k c d=(fun _=>0) from by
      funext z; simp [gncActualRadialSelector,K]]
    simp only [ite_eq_right K]
    refine ⟨contDiffOn_const,gnc_actual_real_sheet_zero_has_every_order O n,?_⟩
    intro x
    rw [gnc_actual_real_radial_word_zero]

theorem gnc_actual_radial_lower_term_has_real_top_coefficient
    (P:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (F:∀ c d:Ix4,ContDiffOn ℝ ∞ (fun z=>P z c d) O)
    (A:∀ c d:Ix4,gncRealSheetVanishBelow O (fun z=>P z c d) (n+1))
    (b i j:Ix4) :
    ContDiffOn ℝ ∞ (fun z=>gncActualRadialLowerTerm P z b i j) O ∧
    gncRealSheetVanishBelow O (fun z=>gncActualRadialLowerTerm P z b i j) n ∧
    ∀x∈O,
    let D := fun c d:Ix4=>gncActualRealRadialWord (n+1) (fun z=>P z c d) x
    gncActualRealRadialWord n (fun z=>gncActualRadialLowerTerm P z b i j) x=
      (if i=1 then D b j else 0)+(if j=1 then D b i else 0)-(if b=1 then D i j else 0) := by
  let X := gncActualRadialSelector P i b j
  let Y := gncActualRadialSelector P j b i
  let Z := gncActualRadialSelector P b i j
  obtain ⟨Xs,Xv,Xr⟩ := gnc_actual_radial_selector_carries_order P O o n F A i b j
  obtain ⟨Ys,Yv,Yr⟩ := gnc_actual_radial_selector_carries_order P O o n F A j b i
  obtain ⟨Zs,Zv,Zr⟩ := gnc_actual_radial_selector_carries_order P O o n F A b i j
  change ContDiffOn ℝ ∞ (fun z=>X z+Y z-Z z) O ∧
    gncRealSheetVanishBelow O (fun z=>X z+Y z-Z z) n ∧ _
  refine ⟨(Xs.add Ys).sub Zs,
    gnc_actual_real_sheet_sub_filtration _ _ O o (Xs.add Ys) Zs n
      (gnc_actual_real_sheet_add_filtration _ _ O o Xs Ys n Xv Yv) Zv,?_⟩
  intro x hx
  dsimp only
  change gncActualRealRadialWord n (fun z=>X z+Y z-Z z) x=_
  rw [gnc_actual_real_radial_word_sub _ _ O o (Xs.add Ys) Zs n x hx]
  have W := gnc_actual_real_radial_word_add X Y O o Xs Ys n hx
  change gncActualRealRadialWord n (fun z=>X z+Y z) x=
    gncActualRealRadialWord n X x+gncActualRealRadialWord n Y x at W
  rw [W,Xr,Yr,Zr]

theorem gnc_actual_connection_principal_has_real_top_coefficient
    (g P:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (F:∀ c d:Ix4,ContDiffOn ℝ ∞ (fun z=>P z c d) O)
    (Q:∀ c d:Ix4,ContDiffOn ℝ ∞ (fun z=>((g z)⁻¹) c d) O)
    (A:∀ c d:Ix4,gncRealSheetVanishBelow O (fun z=>P z c d) (n+1))
    (a i j:Ix4) :
    gncRealSheetVanishBelow O (fun z=>gncActualRadialConnectionPrincipal g P z a i j) n ∧
    ∀x∈O,axisRead 1 x=0→
    let D := Matrix.of fun c d:Ix4=>gncActualRealRadialWord (n+1) (fun z=>P z c d) x
    gncActualRealRadialWord n (fun z=>gncActualRadialConnectionPrincipal g P z a i j) x=
      2*gncSheetLeadingConnectionVariation ((g x)⁻¹) D a i j := by
  let W := fun (b:Ix4) (z:SpaceTimeModel)=>((g z)⁻¹) a b*gncActualRadialLowerTerm P z b i j
  have Y (b:Ix4) := gnc_actual_radial_lower_term_has_real_top_coefficient P O o n F A b i j
  have X (b:Ix4) : ContDiffOn ℝ ∞ (W b) O := (Q a b).mul (Y b).1
  have Z (b:Ix4) : gncRealSheetVanishBelow O (W b) n :=
    gnc_actual_real_sheet_left_smooth_multiplier_filtration _ _ O o n (Q a b) (Y b).1 (Y b).2.1
  refine ⟨gnc_actual_real_sheet_finite_sum_filtration Finset.univ W O o n (fun b _=>X b) (fun b _=>Z b),?_⟩
  intro x hx x0
  dsimp only
  change gncActualRealRadialWord n (fun z=>∑ b:Ix4,W b z) x=_
  rw [gnc_actual_real_radial_word_finite_sum Finset.univ W O o (fun b _=>X b) n x hx]
  unfold gncSheetLeadingConnectionVariation
  rw [show ∀t:ℝ,2*(t/2)=t by intro t;ring]
  apply Finset.sum_congr rfl
  intro b _
  change gncActualRealRadialWord n ((fun z=>((g z)⁻¹) a b)*
    (fun z=>gncActualRadialLowerTerm P z b i j)) x=_
  rw [gnc_actual_radial_word_top_smooth_multiplier _ _ O o n (Q a b) (Y b).1 (Y b).2.1 x hx x0,
    (Y b).2.2 x hx]
  rfl

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_lower_term_has_real_top_coefficient
#print axioms EMClassification.WedgeEdge.gnc_actual_connection_principal_has_real_top_coefficient