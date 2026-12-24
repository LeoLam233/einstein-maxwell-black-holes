import TOD2_CORNER_GNC_ACTUAL_SHEET_FILTRATION_LINEAR_R6

namespace EMClassification.WedgeEdge
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_real_sheet_filtration_preserved_by_open_germ
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (E:EqOn f g O) (n:ℕ)
    (H:gncRealSheetVanishBelow O g n) : gncRealSheetVanishBelow O f n := by
  have J (k:ℕ) : EqOn (gncActualRealRadialWord k f) (gncActualRealRadialWord k g) O := by
    induction k with
    | zero => exact E
    | succ k IH =>
      intro x hx
      have A : gncActualRealRadialWord k f=ᶠ[𝓝 x] gncActualRealRadialWord k g :=
        (show ∀ᶠ z in 𝓝 x,z∈O from o.mem_nhds hx).mono (fun _ hz=>IH hz)
      change chartPartial (gncActualRealRadialWord k f) x 1=chartPartial (gncActualRealRadialWord k g) x 1
      unfold chartPartial
      rw [A.fderiv_eq]
  intro x hx x0 k hk
  exact (J k hx).trans (H x hx x0 k hk)

theorem gnc_actual_real_sheet_zero_has_every_order
    (O:Set SpaceTimeModel) (n:ℕ) : gncRealSheetVanishBelow O (fun _=>0) n := by
  have E (k:ℕ) : gncActualRealRadialWord k (fun _=>0)=fun _=>0 := by
    induction k with
    | zero => rfl
    | succ k IH =>
      funext x
      change chartPartial (gncActualRealRadialWord k (fun _=>0)) x 1=0
      rw [IH]
      simp [chartPartial]
  intro x hx x0 k hk
  rw [E]

theorem gnc_actual_real_sheet_sub_filtration
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (G:ContDiffOn ℝ ∞ g O) (n:ℕ)
    (A:gncRealSheetVanishBelow O f n) (B:gncRealSheetVanishBelow O g n) :
    gncRealSheetVanishBelow O (fun z=>f z-g z) n := by
  have C := gnc_actual_real_sheet_scale_filtration (-1) g O o G n B
  have D : ContDiffOn ℝ ∞ (fun z=>(-1:ℝ)*g z) O := contDiffOn_const.mul G
  apply gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o _ n
    (gnc_actual_real_sheet_add_filtration f _ O o F D n A C)
  intro z hz
  ring

theorem gnc_actual_real_sheet_finite_sum_filtration
    {ι:Type*} (s:Finset ι) (u:ι→SpaceTimeModel→ℝ)
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (U:∀ i∈s,ContDiffOn ℝ ∞ (u i) O)
    (H:∀ i∈s,gncRealSheetVanishBelow O (u i) n) :
    gncRealSheetVanishBelow O (fun z=>∑ i∈s,u i z) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using gnc_actual_real_sheet_zero_has_every_order O n
  | insert i s hi IH =>
    have A := U i (Finset.mem_insert_self i s)
    have B := H i (Finset.mem_insert_self i s)
    have Us (j:ι) (hj:j∈s) := U j (Finset.mem_insert_of_mem hj)
    have Hs (j:ι) (hj:j∈s) := H j (Finset.mem_insert_of_mem hj)
    have SU : ContDiffOn ℝ ∞ (fun z=>∑ j∈s,u j z) O := by
      simpa only [Finset.sum_apply] using ContDiffOn.sum Us
    simpa only [Finset.sum_insert hi] using
      gnc_actual_real_sheet_add_filtration (u i) (fun z=>∑ j∈s,u j z)
        O o A SU n B (IH Us Hs)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_real_sheet_finite_sum_filtration
