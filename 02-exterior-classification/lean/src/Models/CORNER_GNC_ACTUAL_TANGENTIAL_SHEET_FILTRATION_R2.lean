import TOD2_CORNER_GNC_ACTUAL_REAL_SHEET_RADIAL_FILTRATION_R3

/-! On a true open GNC chart, a tangential derivative preserves
the genuine normal-jet filtration. It differentiates the sheet
restriction, not a transverse assertion about a single point. -/
namespace EMClassification.WedgeEdge
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_sheet_tangential_derivative_of_zero
    (u:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (x:SpaceTimeModel) (hx:x∈O) (xr:axisRead 1 x=0)
    (k:Ix4) (hk:k≠1) (D:DifferentiableAt ℝ u x)
    (U:∀ y∈O,axisRead 1 y=0→u y=0) :
    chartPartial u x k=0 := by
  let V : ℝ →L[ℝ] SpaceTimeModel := ContinuousLinearMap.toSpanSingleton ℝ (eAxis k)
  let Z := fun t:ℝ=>x+V t
  have C : Continuous Z := continuous_const.add V.continuous
  have Z0 : Z 0=x := by simp [Z]
  have M : ∀ᶠ t in 𝓝 (0:ℝ),Z t∈O := by
    apply C.continuousAt.tendsto
    rw [Z0]
    exact o.mem_nhds hx
  have a0 : axisRead 1 (eAxis k)=0 := by simp [axisRead,eAxis,Ne.symm hk]
  have R (t:ℝ) : axisRead 1 (Z t)=0 := by
    simp only [Z,V,map_add,ContinuousLinearMap.toSpanSingleton_apply,map_smul,a0,xr,smul_zero,add_zero]
  have E : (fun t=>u (Z t))=ᶠ[𝓝 (0:ℝ)] (fun _=>0) := M.mono fun t ht=>U _ ht (R t)
  have W : HasFDerivAt Z V 0 := by
    exact V.hasFDerivAt.const_add x
  have F : HasFDerivAt u (fderiv ℝ u x) (Z 0) := by
    rw [Z0]
    exact D.hasFDerivAt
  have T := (F.comp 0 W).fderiv
  have K : fderiv ℝ (u ∘ Z) 0=fderiv ℝ (fun _ : ℝ=>(0:ℝ)) 0 := E.fderiv_eq
  have J := congrArg (fun L : ℝ →L[ℝ] ℝ=>L 1) (T.symm.trans K)
  simpa [chartPartial,V,ContinuousLinearMap.toSpanSingleton_apply] using J

theorem gnc_actual_real_sheet_tangential_derivative_preserves_order
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (n:ℕ) (j:Ix4) (J:j≠1)
    (h:gncRealSheetVanishBelow O f n) :
    gncRealSheetVanishBelow O (fun z=>chartPartial f z j) n := by
  intro x hx x0 k hk
  rw [←gnc_actual_radial_word_commutes_with_coordinate_derivative f O o F k j hx]
  apply gnc_actual_sheet_tangential_derivative_of_zero _ O o x hx x0 j J
  · exact ((gnc_actual_radial_word_smoothOn f O o F k).contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)
  · intro y hy y0
    exact h y hy y0 k hk

theorem gnc_actual_real_sheet_filtration_weakens
    (O:Set SpaceTimeModel) (f:SpaceTimeModel→ℝ) (n m:ℕ) (H:n≤m) :
    gncRealSheetVanishBelow O f m→gncRealSheetVanishBelow O f n := by
  intro h x hx x0 k hk
  exact h x hx x0 k (hk.trans_le H)

theorem gnc_actual_real_sheet_filtration_extend_one
    (O:Set SpaceTimeModel) (f:SpaceTimeModel→ℝ) (n:ℕ)
    (h:gncRealSheetVanishBelow O f n)
    (top:∀ x∈O,axisRead 1 x=0→gncActualRealRadialWord n f x=0) :
    gncRealSheetVanishBelow O f (n+1) := by
  intro x hx x0 k hk
  by_cases K:k=n
  · subst k
    exact top x hx x0
  · exact h x hx x0 k (by omega)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_sheet_tangential_derivative_of_zero
#print axioms EMClassification.WedgeEdge.gnc_actual_real_sheet_tangential_derivative_preserves_order
#print axioms EMClassification.WedgeEdge.gnc_actual_real_sheet_filtration_extend_one
