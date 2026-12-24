import TOD2_CORNER_GNC_ACTUAL_CHRISTOFFEL_TOP_SUPPORT_FROM_SAME_G

/-! The screen-divergence and connection-trace rows in the
original ∂v Ricci_ab are one genuine normal order higher. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_angular_remaining_Ricci_linear_rows_high
    (f h2 h3 g22 g23 g33:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (n:ℕ) (i j:Ix4) (hi:gncScreenSlot i) (hj:gncScreenSlot j)
    (F:∀ a b:Ix4,ContDiffOn ℝ ∞
      (fun z=>gncActualRadialMetric f h2 h3 g22 g23 g33 z a b) O)
    (N:∀z∈O,(gncActualRadialMetric f h2 h3 g22 g23 g33 z).det<0)
    (D:∀z∈O,gncScreenDet (g22 z) (g23 z) (g33 z)≠0)
    (A:∀ a b:Ix4,gncRealSheetVanishBelow O (fun z=>gncActualMetricTimeVariation
      (gncActualRadialMetric f h2 h3 g22 g23 g33) z a b) (n+1))
    (B:∀a b:Ix4,(a=0∨a=1∨b=0∨b=1)→gncRealSheetVanishBelow O
      (fun z=>gncActualMetricTimeVariation (gncActualRadialMetric f h2 h3 g22 g23 g33) z a b) (n+2)) :
    gncRealSheetVanishBelow O
      (fun z=>gncAngularRemainingLinearRows (gncActualRadialMetric f h2 h3 g22 g23 g33) z i j) (n+1) := by
  let g := gncActualRadialMetric f h2 h3 g22 g23 g33
  let U := fun (a b c:Ix4) (z:SpaceTimeModel)=>gncOriginalConnectionDot g z a b c
  have Us (a b c:Ix4) : ContDiffOn ℝ ∞ (U a b c) O :=
    gnc_actual_smooth_partial_on_open _ O o (gnc_actual_same_Christoffel_smooth_on g O o F N a b c) 0
  have off (a b c:Ix4) (K:¬gncPossibleExceptionalVariation a b c) :
      gncRealSheetVanishBelow O (U a b c) (n+1) := by
    have V := gnc_actual_same_connection_first_surviving_word g O o F N n A a b c
    apply gnc_actual_real_sheet_filtration_extend_one _ _ n V.1
    intro x hx xr
    let C : GMat := Matrix.of fun a b=>gncActualRealRadialWord (n+1)
      (fun z=>gncActualMetricTimeVariation g z a b) x
    have Q := gnc_actual_sheet_inverse_reads_null_time_and_radial f h2 h3 g22 g23 g33 x xr (D x hx)
    have Cz (a b:Ix4) (J:a=0∨a=1∨b=0∨b=1) : C a b=0 :=
      B a b J x hx xr (n+1) (Nat.lt_succ_self _)
    have T := gnc_sheet_leading_connection_variation_support ((g x)⁻¹) C Q.1 Q.2.1 Q.2.2.1 Q.2.2.2
      (fun k=>Cz 0 k (Or.inl rfl)) (fun k=>Cz 1 k (Or.inr (Or.inl rfl)))
      (fun k=>Cz k 0 (Or.inr (Or.inr (Or.inl rfl)))) (fun k=>Cz k 1 (Or.inr (Or.inr (Or.inr rfl))))
      a b c K
    exact (V.2 x hx xr).trans T
  have K2 : ¬gncPossibleExceptionalVariation 2 i j := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [gncPossibleExceptionalVariation,gncScreenSlot]
  have K3 : ¬gncPossibleExceptionalVariation 3 i j := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [gncPossibleExceptionalVariation,gncScreenSlot]
  have Kt (k:Ix4) : ¬gncPossibleExceptionalVariation k i k := by
    rcases hi with rfl|rfl <;> fin_cases k <;> simp [gncPossibleExceptionalVariation,gncScreenSlot]
  let T := fun z=>∑k:Ix4,U k i k z
  have Ts : ContDiffOn ℝ ∞ T O := ContDiffOn.sum fun k _=>Us k i k
  have TV : gncRealSheetVanishBelow O T (n+1) :=
    gnc_actual_real_sheet_finite_sum_filtration Finset.univ _ O o (n+1)
      (fun k _=>Us k i k) (fun k _=>off k i k (Kt k))
  have j1 : j≠1 := by rcases hj with rfl|rfl <;> decide
  have p2 := gnc_actual_real_sheet_tangential_derivative_preserves_order _ O o
    (Us 2 i j) (n+1) 2 (by decide) (off 2 i j K2)
  have p3 := gnc_actual_real_sheet_tangential_derivative_preserves_order _ O o
    (Us 3 i j) (n+1) 3 (by decide) (off 3 i j K3)
  have pt := gnc_actual_real_sheet_tangential_derivative_preserves_order _ O o Ts (n+1) j j1 TV
  have P2 := gnc_actual_smooth_partial_on_open _ O o (Us 2 i j) 2
  have P3 := gnc_actual_smooth_partial_on_open _ O o (Us 3 i j) 3
  have Pt := gnc_actual_smooth_partial_on_open _ O o Ts j
  have R := gnc_actual_real_sheet_sub_filtration _ _ O o (P2.add P3) Pt (n+1)
    (gnc_actual_real_sheet_add_filtration _ _ O o P2 P3 (n+1) p2 p3) pt
  apply gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o _ (n+1) R
  intro x hx
  change gncAngularRemainingLinearRows g x i j=_
  unfold gncAngularRemainingLinearRows
  have V := actual_partial_fun_sum (fun k:Ix4=>U k i k) x j
    (fun k=>((Us k i k).contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))
  change chartPartial (U 2 i j) x 2+chartPartial (U 3 i j) x 3-
    (∑k:Ix4,chartPartial (U k i k) x j)=
    chartPartial (U 2 i j) x 2+chartPartial (U 3 i j) x 3-chartPartial T x j
  rw [show chartPartial T x j=∑k:Ix4,chartPartial (U k i k) x j from V]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_angular_remaining_Ricci_linear_rows_high