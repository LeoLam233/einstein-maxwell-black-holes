import TOD2_CORNER_GNC_ACTUAL_TRUE_RADIAL_TOP_CONNECTION_R2

/-! Direct producer of the leading actual ∂vΓ support, for use
by the original angular Ricci cancellation. The inputs are the
genuine metric time jets, not independently chosen Γ data. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open EMClassification.ConverseGlue EMClassification.KNConverse
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_same_metric_inverse_smooth_on
    (g:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O)
    (G:∀a b:Ix4,ContDiffOn ℝ ∞ (fun z=>g z a b) O)
    (N:∀x∈O,(g x).det<0) (a b:Ix4) :
    ContDiffOn ℝ ∞ (fun z=>((g z)⁻¹) a b) O := by
  intro x hx
  exact (converse_actual_full_matrix_inverse_smooth g x
    (fun c d=>(G c d).contDiffAt (o.mem_nhds hx))
    (isUnit_iff_ne_zero.mpr (N x hx).ne) a b).contDiffWithinAt

theorem gnc_actual_same_Christoffel_smooth_on
    (g:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O)
    (G:∀a b:Ix4,ContDiffOn ℝ ∞ (fun z=>g z a b) O)
    (N:∀x∈O,(g x).det<0) (a i j:Ix4) :
    ContDiffOn ℝ ∞ (fun z=>christoffel g z a i j) O := by
  let W := fun (b:Ix4) (z:SpaceTimeModel)=>((g z)⁻¹) a b*
    gncActualConnectionLowerTerm g z b i j
  change ContDiffOn ℝ ∞ (fun z=>(∑ b:Ix4,W b z)/2) O
  apply ContDiffOn.div_const
  have wf (b:Ix4) : ContDiffOn ℝ ∞ (W b) O :=
    (gnc_actual_same_metric_inverse_smooth_on g O o G N a b).mul
      (((gnc_actual_smooth_partial_on_open _ O o (G b j) i).add
        (gnc_actual_smooth_partial_on_open _ O o (G b i) j)).sub
        (gnc_actual_smooth_partial_on_open _ O o (G i j) b))
  exact ContDiffOn.sum fun b _=>wf b

theorem gnc_actual_same_connection_first_surviving_word
    (g:Cov2) (O:Set SpaceTimeModel) (o:IsOpen O)
    (G:∀a b:Ix4,ContDiffOn ℝ ∞ (fun z=>g z a b) O)
    (N:∀x∈O,(g x).det<0) (n:ℕ)
    (A:∀a b:Ix4,gncRealSheetVanishBelow O (fun z=>gncActualMetricTimeVariation g z a b) (n+1))
    (a i j:Ix4) :
    gncRealSheetVanishBelow O (fun z=>gncOriginalConnectionDot g z a i j) n ∧
    ∀x∈O,axisRead 1 x=0→
      let D := Matrix.of fun c d:Ix4=>
        gncActualRealRadialWord (n+1) (fun z=>gncActualMetricTimeVariation g z c d) x
      gncActualRealRadialWord n (fun z=>gncOriginalConnectionDot g z a i j) x=
        gncSheetLeadingConnectionVariation ((g x)⁻¹) D a i j := by
  let V := fun z=>gncOriginalConnectionDot g z a i j
  let P := gncActualMetricTimeVariation g
  let B := fun z=>gncActualRadialConnectionPrincipal g P z a i j
  have Vf : ContDiffOn ℝ ∞ V O :=
    gnc_actual_smooth_partial_on_open _ O o (gnc_actual_same_Christoffel_smooth_on g O o G N a i j) 0
  have Pf (c d:Ix4) : ContDiffOn ℝ ∞ (fun z=>P z c d) O :=
    gnc_actual_smooth_partial_on_open _ O o (G c d) 0
  have Qf := gnc_actual_same_metric_inverse_smooth_on g O o G N
  have Bf : ContDiffOn ℝ ∞ B O := by
    change ContDiffOn ℝ ∞ (fun z=>∑ b:Ix4,((g z)⁻¹) a b*gncActualRadialLowerTerm P z b i j) O
    exact ContDiffOn.sum fun b _=>(Qf a b).mul
      (gnc_actual_radial_lower_term_has_real_top_coefficient P O o n Pf A b i j).1
  have R := gnc_actual_original_connection_variation_has_only_radial_principal g O o (n+1) G N A a i j
  obtain ⟨BV,BR⟩ := gnc_actual_connection_principal_has_real_top_coefficient g P O o n Pf Qf A a i j
  change gncRealSheetVanishBelow O (fun z=>2*V z-B z) (n+1) at R
  refine ⟨?_,?_⟩
  · have Rn := gnc_actual_real_sheet_filtration_weakens _ _ _ _ (Nat.le_succ n) R
    have Rf : ContDiffOn ℝ ∞ (fun z=>2*V z-B z) O := (contDiffOn_const.mul Vf).sub Bf
    have T := gnc_actual_real_sheet_add_filtration _ _ O o Rf Bf n Rn BV
    have E : (fun z=>((2:ℝ)*V z-B z)+B z)=(fun z=>2*V z) := by funext z;ring
    rw [E] at T
    have U := gnc_actual_real_sheet_scale_filtration (1/2) _ O o (contDiffOn_const.mul Vf) n T
    have W : (fun z=>(1/2:ℝ)*(2*V z))=V := by funext z;ring
    rw [W] at U
    exact U
  · intro x hx x0
    have H := R x hx x0 n (Nat.lt_succ_self n)
    rw [gnc_actual_real_radial_word_sub _ _ O o (contDiffOn_const.mul Vf) Bf n x hx] at H
    have J := gnc_actual_real_radial_word_scale 2 V O o Vf n hx
    change gncActualRealRadialWord n (fun z=>2*V z) x=2*gncActualRealRadialWord n V x at J
    rw [J,BR x hx x0] at H
    change gncActualRealRadialWord n V x=_
    linarith only [H]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_same_connection_first_surviving_word