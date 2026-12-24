import TOD2_CORNER_GNC_ACTUAL_ANGULAR_RICCI_TOP_TRANSPORT_R4
import TOD2_CORNER_GNC_ACTUAL_ANGULAR_RICCI_LINEAR_FROM_TRUE_G_R2
import TOD2_CORNER_GNC_ACTUAL_ANGULAR_RADIAL_REMAINDER_TIME_ORDER_R3
import TOD2_CORNER_GNC_ACTUAL_THREE_SHEET_ZERO_CONNECTIONS_R2
import TOD2_CORNER_GNC_ACTUAL_ANGULAR_RICCI_PRODUCT_FROM_TRUE_G

/-! Assembled C30R actual angular Ricci top transport, with the
normal part, linear trace and quadratic connection cancellation
all read from the same original GNC metric. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1200000 in
theorem gnc_true_angular_Ricci_transverse_transport_same_metric
    (κ:ℝ) (f1 h2 h3 g22 g23 g33:SpaceTimeModel→ℝ)
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (X:∀z∈O,gncScreenDet (g22 z) (g23 z) (g33 z)≠0)
    (HF:gncActualTimeFlatOrder O n f1)
    (H2:gncActualTimeFlatOrder O (n+1) h2) (H3:gncActualTimeFlatOrder O (n+1) h3)
    (G22:gncActualTimeFlatOrder O (n+1) g22) (G23:gncActualTimeFlatOrder O (n+1) g23)
    (G33:gncActualTimeFlatOrder O (n+1) g33)
    (i j:Ix4) (hi:gncScreenSlot i) (hj:gncScreenSlot j)
    (x:SpaceTimeModel) (hx:x∈O) (xr:axisRead 1 x=0) :
    let g := gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f1 z) h2 h3 g22 g23 g33
    let P := fun z=>gncActualMetricTimeVariation g z i j
    (∀ z∈O,(g z).det<0)→
    gncActualRealRadialWord n (fun z=>chartPartial (fun u=>ricci g u i j) z 0) x=
      -(chartPartial (gncActualRealRadialWord (n+1) P) x 0+
        κ*(n+1:ℕ)*gncActualRealRadialWord (n+1) P x) := by
  let f := fun z=> -2*κ+axisRead 1 z*f1 z
  let g := gncActualRadialMetric f h2 h3 g22 g23 g33
  let P := fun z=>gncActualMetricTimeVariation g z i j
  let Rg := gncTrueAngularRadialConnectionRemainder κ f1 h2 h3 g22 g23 g33 i j
  let R := gncActualTimePartial Rg
  let L := fun z=>gncAngularRemainingLinearRows g z i j
  let Q := fun z=>gncAngularRemainingProducts g z i j
  let C := fun z=>chartPartial (fun u=>ricci g u i j) z 0
  dsimp only
  intro Neg
  change gncActualRealRadialWord n C x=_
  have ft : gncActualTimeFlatOrder O (n+1) f :=
    gnc_actual_time_flat_add _ _ O o (n+1) (gnc_actual_time_flat_const O (n+1) (-2*κ))
      (gnc_actual_time_flat_radial_factor O o n f1 HF)
  have F (a b:Ix4) : ContDiffOn ℝ ∞ (fun z=>g z a b) O := by
    have A := ((axisRead 1).contDiff.contDiffOn).mul ft.1
    have B := ((axisRead 1).contDiff.contDiffOn).mul H2.1
    have D := ((axisRead 1).contDiff.contDiffOn).mul H3.1
    fin_cases a <;> fin_cases b <;>
      first | exact A | exact B | exact D | exact G22.1 | exact G23.1 | exact G33.1 | exact contDiffOn_const
  have Pf : ContDiffOn ℝ ∞ P O := gnc_actual_smooth_partial_on_open _ O o (F i j) 0
  have Rt := gnc_actual_angular_radial_Gamma_time_remainder_one_higher κ f1 h2 h3 g22 g23 g33 O o n
    X HF H2 H3 G22 G23 G33 i j hi hj
  have RF : ContDiffOn ℝ ∞ R O := gnc_actual_smooth_partial_on_open _ O o Rt.1 0
  obtain ⟨A,B⟩ := gnc_actual_original_written_P_high_time_and_radial_slots f h2 h3 g22 g23 g33 O o (n+1)
    ft.1 H2.1 H3.1 ft.2 H2.2 H3.2 G22.2 G23.2 G33.2
  have LV : gncRealSheetVanishBelow O L (n+1) :=
    gnc_actual_angular_remaining_Ricci_linear_rows_high f h2 h3 g22 g23 g33 O o n i j hi hj F Neg X A B
  have Γ (a b c:Ix4) := gnc_actual_same_Christoffel_smooth_on g O o F Neg a b c
  have U (a b c:Ix4) := gnc_actual_smooth_partial_on_open _ O o (Γ a b c) 0
  have W (a b c d:Ix4) := gnc_actual_smooth_partial_on_open _ O o (U a b c) d
  have LF : ContDiffOn ℝ ∞ L O := ((W 2 i j 2).add (W 3 i j 3)).sub
    (ContDiffOn.sum fun k _=>W k i k j)
  have QF : ContDiffOn ℝ ∞ Q O :=
    ContDiffOn.sum fun k _=>ContDiffOn.sum fun l _=>
      (((U k k l).mul (Γ l i j)).add ((Γ k k l).mul (U l i j))).sub
        (((U k j l).mul (Γ l i k)).add ((Γ k j l).mul (U l i k)))
  have g0 (w:SpaceTimeModel→ℝ) (H:gncActualTimeFlatOrder O (n+1) w) :
      chartPartial w x 0=0 := H.2 x hx xr 0 (Nat.zero_lt_succ n)
  obtain ⟨radial,mixed,trace⟩ := gnc_actual_original_three_sheet_zero_connections f h2 h3 g22 g23 g33
    x xr (X x hx) ((H2.1.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))
    ((H3.1.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp))
    (g0 g22 G22) (g0 g23 G23) (g0 g33 G33)
  have Q0 := gnc_actual_angular_ricci_products_vanish_from_same_metric f h2 h3 g22 g23 g33 O o x hx xr
    (X x hx) n i j hi hj F Neg A B radial mixed trace
  have QV : gncActualRealRadialWord n Q x=0 := by
    change gncActualTaylorReal n (fun r=>Q (gncRadialAffine x r))=0 at Q0
    unfold gncActualTaylorReal at Q0
    rw [gnc_actual_radial_profile_reads_actual_sheet_word Q O o QF x hx] at Q0
    have h0 : (n.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (div_eq_zero_iff.mp Q0).resolve_right h0
  have E : EqOn C (fun z=> -(chartPartial (fun y=>chartPartial P y 0) z 1)-
    κ*chartPartial (fun y=>axisRead 1 y*chartPartial P y 1) z 1+chartPartial R z 1/2+L z+Q z) O := by
    intro z hz
    have J (w:SpaceTimeModel) (hw:w∈O) :
        ContDiffAt ℝ 2 (fun u=>g u i j) w :=
      ((F i j).contDiffAt (o.mem_nhds hw)).of_le (by simp)
    have T0 : ∀ᶠ w in 𝓝 z,gncOriginalConnectionDot g w 0 i j=
        (-1/2)*chartPartial P w 1 := Filter.Eventually.mono (o.mem_nhds hz) fun w hw=>
      gnc_original_time_derivative_of_upper_time_Christoffel
        (fun y=>axisRead 1 y*f y) (fun y=>axisRead 1 y*h2 y) (fun y=>axisRead 1 y*h3 y)
        g22 g23 g33 w i j (Filter.Eventually.mono (o.mem_nhds hw) (fun _ hp=>X _ hp)) (J w hw)
    have T1 : ∀ᶠ w in 𝓝 z,gncOriginalConnectionDot g w 1 i j=
        (-1/2)*(chartPartial P w 0+2*κ*axisRead 1 w*chartPartial P w 1)+R w/2 :=
      Filter.Eventually.mono (o.mem_nhds hz) fun w hw=>by
        have Y := gnc_actual_Gamma_radial_time_variation_with_exact_remainder κ f1 h2 h3 g22 g23 g33
          w i j hi hj (Filter.Eventually.mono (o.mem_nhds hw) fun a ha=>
            ⟨X a ha,((H2.1.contDiffAt (o.mem_nhds ha)).differentiableAt (by simp)),
              ((H3.1.contDiffAt (o.mem_nhds ha)).differentiableAt (by simp))⟩)
          (J w hw) (((Γ 1 i j).contDiffAt (o.mem_nhds hw)).differentiableAt (by simp))
          ((Rt.1.contDiffAt (o.mem_nhds hw)).differentiableAt (by simp))
        change 2*gncOriginalConnectionDot g w 1 i j=
          -(chartPartial P w 0+2*κ*axisRead 1 w*chartPartial P w 1)+R w at Y
        linarith only [Y]
    exact gnc_original_angular_Ricci_time_variation_lifts_actual_principal g z i j κ R
      (fun a b c=>((Γ a b c).contDiffAt (o.mem_nhds hz)).of_le (by simp))
      ((Pf.contDiffAt (o.mem_nhds hz)).of_le (by simp))
      ((RF.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp)) T0 T1
  exact gnc_actual_angular_Ricci_top_word_transport_from_true_rows P C R L Q κ O o n x hx xr
    Pf RF LF QF Rt.2 LV QV E

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_true_angular_Ricci_transverse_transport_same_metric