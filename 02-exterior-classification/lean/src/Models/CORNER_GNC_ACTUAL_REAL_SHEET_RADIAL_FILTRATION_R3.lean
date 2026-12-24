import TOD2_CORNER_GNC_ACTUAL_RADIAL_WORD_COMMUTATION_R4
import TOD2_CORNER_GNC_ACTUAL_TAYLOR_PRODUCT_ORDER

/-! A real radial Taylor filtration on the actual same GNC sheet.
Leibniz is applied to the genuine affine radial pullback. -/
namespace EMClassification.WedgeEdge
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def gncRealSheetVanishBelow (O:Set SpaceTimeModel) (f:SpaceTimeModel→ℝ) (n:ℕ) : Prop :=
  ∀ x∈O,axisRead 1 x=0→∀ k<n,gncActualRealRadialWord k f x=0

theorem gnc_actual_radial_word_succ_eq_commuted_derivative
    (f:SpaceTimeModel→ℝ) (n:ℕ) :
    gncActualRealRadialWord n (fun z=>chartPartial f z 1)=gncActualRealRadialWord (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun z=>chartPartial (gncActualRealRadialWord n (fun z=>chartPartial f z 1)) z 1)=_
    rw [ih]
    rfl

theorem gnc_actual_real_sheet_radial_derivative_costs_one_order
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (n:ℕ)
    (H:gncRealSheetVanishBelow O f (n+1)) :
    gncRealSheetVanishBelow O (fun z=>chartPartial f z 1) n := by
  intro x hx x0 k hk
  rw [gnc_actual_radial_word_succ_eq_commuted_derivative]
  exact H x hx x0 _ (by omega)

theorem gnc_actual_radial_profile_smoothAt
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (x:SpaceTimeModel) (hx:x∈O) :
    ContDiffAt ℝ ∞ (fun r=>f (gncRadialAffine x r)) 0 := by
  have q0 : gncRadialAffine x 0=x := by simp [gncRadialAffine]
  have L : ContDiffAt ℝ ∞ (gncRadialAffine x) 0 := by
    let V : ℝ→L[ℝ]SpaceTimeModel := ContinuousLinearMap.toSpanSingleton ℝ (eAxis 1)
    have A : ContDiffAt ℝ ∞ (fun r=>x+V r) 0 := contDiffAt_const.add V.contDiff.contDiffAt
    have B : gncRadialAffine x=(fun r=>x+V r) := by
      funext r
      simp only [V,gncRadialAffine,ContinuousLinearMap.toSpanSingleton_apply]
    rw [B]
    exact A
  have E : gncRadialAffine x 0∈O := by simpa only [q0] using hx
  exact ContDiffAt.comp (f:=gncRadialAffine x) 0 (F.contDiffAt (o.mem_nhds E)) L

theorem gnc_actual_radial_profile_reads_actual_sheet_word
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (x:SpaceTimeModel) (hx:x∈O) (n:ℕ) :
    iteratedDeriv n (fun r=>f (gncRadialAffine x r)) 0=gncActualRealRadialWord n f x := by
  have q0 : gncRadialAffine x 0=x := by simp [gncRadialAffine]
  have H := gnc_actual_real_radial_word_reads_iteratedDeriv f O o F x n 0
    (show gncRadialAffine x 0∈O by simpa only [q0] using hx)
  rw [q0] at H
  exact H.symm

theorem gnc_actual_real_sheet_taylor_orders_add_under_product
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (p q:ℕ)
    (F:ContDiffOn ℝ ∞ f O) (G:ContDiffOn ℝ ∞ g O)
    (A:gncRealSheetVanishBelow O f p) (B:gncRealSheetVanishBelow O g q) :
    gncRealSheetVanishBelow O (f*g) (p+q) := by
  intro x hx x0 m hm
  have D : ContDiffOn ℝ ∞ (f*g) O := F.mul G
  rw [←gnc_actual_radial_profile_reads_actual_sheet_word (f*g) O o D x hx]
  change iteratedDeriv m ((fun r=>f (gncRadialAffine x r))*(fun r=>g (gncRadialAffine x r))) 0=0
  apply gnc_actual_product_has_no_lower_Taylor_orders _ _ p q _ hm
    ((gnc_actual_radial_profile_smoothAt f O o F x hx).of_le (by simp))
    ((gnc_actual_radial_profile_smoothAt g O o G x hx).of_le (by simp))
  · intro i hi
    rw [gnc_actual_radial_profile_reads_actual_sheet_word f O o F x hx]
    exact A x hx x0 i hi
  · intro i hi
    rw [gnc_actual_radial_profile_reads_actual_sheet_word g O o G x hx]
    exact B x hx x0 i hi

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_real_sheet_radial_derivative_costs_one_order
#print axioms EMClassification.WedgeEdge.gnc_actual_real_sheet_taylor_orders_add_under_product
