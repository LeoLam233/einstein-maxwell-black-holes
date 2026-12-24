import TOD2_CORNER_GNC_ACTUAL_MAXWELL_FILTER_ADVANCE_R2
import TOD2_CORNER_GNC_ACTUAL_ORIGINAL_PERIODIC_MAXWELL_R3
import TOD2_CORNER_GNC_ACTUAL_LAST_MAXWELL_E_ADVANCE_R3

/-! Once the genuine periodic cancellation is obtained, the exact
same two Maxwell closures advance all literal screen slots. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem gnc_actual_complex_dot_jet_zero_reads_both
    (Z:SpaceTimeModel→Fin 2→ℂ) (n:ℕ) (x:SpaceTimeModel)
    (H:gncActualComplexDotJet n Z x=0) (i:Fin 2) :
    gncActualDotJet n (fun z=>(Z z i).re) x=0 ∧
    gncActualDotJet n (fun z=>(Z z i).im) x=0 := by
  exact ⟨congrArg Complex.re (congr_fun H i),congrArg Complex.im (congr_fun H i)⟩

set_option maxHeartbeats 1300000 in
theorem gnc_actual_same_closed_Maxwell_screen_advance
    (Z:SpaceTimeModel→Two) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (Zsk:∀z∈O,skew (Z z)) (ZD:∀z∈O,∀i j,DifferentiableAt ℝ (fun w=>Z w i j) z)
    (closed:∀z∈O,dTwo (dChartTwo Z z)=0)
    (XT:∀i:Fin 2,gncActualComplexTimeFlatOrder O (n+1) (fun z=>Z z 0 (gncOriginalScreenAxis i)))
    (JT:∀i:Fin 2,gncActualComplexTimeFlatOrder O n (fun z=>Z z 1 (gncOriginalScreenAxis i)))
    (BT:∀i j:Fin 2,gncActualComplexTimeFlatOrder O (n+1)
      (fun z=>Z z (gncOriginalScreenAxis i) (gncOriginalScreenAxis j)))
    (ET:gncActualComplexTimeFlatOrder O (n+1) (fun z=>Z z 0 1))
    (Jz:∀x∈O,axisRead 1 x=0→
      gncActualComplexDotJet n (fun z i=>Z z 1 (gncOriginalScreenAxis i)) x=0) :
    (∀i:Fin 2,gncActualComplexTimeFlatOrder O (n+1) (fun z=>Z z 1 (gncOriginalScreenAxis i))) ∧
    (∀i:Fin 2,gncActualComplexTimeFlatOrder O (n+2) (fun z=>Z z 0 (gncOriginalScreenAxis i))) ∧
    ∀i j:Fin 2,gncActualComplexTimeFlatOrder O (n+2)
      (fun z=>Z z (gncOriginalScreenAxis i) (gncOriginalScreenAxis j)) := by
  let a:=gncOriginalScreenAxis
  let X:=fun i z=>Z z 0 (a i)
  let J:=fun i z=>Z z 1 (a i)
  let B:=fun i j z=>Z z (a i) (a j)
  let E:=fun z=>Z z 0 1
  have Sk (z:SpaceTimeModel) (Zr:z∈O) : ∀ᶠ w in 𝓝 z,skew (Z w) :=
    (show ∀ᶠw in 𝓝 z,w∈O from o.mem_nhds Zr).mono Zsk
  have run (i j:Fin 2) (L:ℂ→L[ℝ]ℝ)
      (xT:gncActualTimeFlatOrder O (n+1) (fun z=>L (X i z)))
      (bT:gncActualTimeFlatOrder O (n+1) (fun z=>L (B i j z)))
      (jiT:gncActualTimeFlatOrder O n (fun z=>L (J i z)))
      (jjT:gncActualTimeFlatOrder O n (fun z=>L (J j z)))
      (eT:gncActualTimeFlatOrder O (n+1) (fun z=>L (E z)))
      (ji:∀z∈O,axisRead 1 z=0→gncActualDotJet n (fun w=>L (J i w)) z=0)
      (jj:∀z∈O,axisRead 1 z=0→gncActualDotJet n (fun w=>L (J j w)) z=0) :=
    gnc_actual_Maxwell_X_B_advance_from_true_radial_J_zero O o n
      (fun z=>L (X i z)) (fun z=>L (B i j z)) (fun z=>L (J i z)) (fun z=>L (J j z))
      (fun z=>L (E z)) (a i) (a j) (gnc_original_screen_axis_ne_radial i)
      (gnc_original_screen_axis_ne_radial j) xT bT jiT jjT eT ji jj
      (fun z Zr=>gnc_actual_original_Faraday_real_radial_X L Z z (a i) (Sk z Zr) (ZD z Zr) (closed z Zr))
      (fun z Zr=>gnc_actual_original_Faraday_real_radial_B L Z z (a i) (a j) (Sk z Zr) (ZD z Zr) (closed z Zr))
  have jr (i:Fin 2) (z:SpaceTimeModel) (Zr:z∈O) (R:axisRead 1 z=0) :=
    gnc_actual_complex_dot_jet_zero_reads_both (fun w i=>J i w) n z (Jz z Zr R) i
  have RR (i j:Fin 2) := run i j Complex.reCLM (XT i).1 (BT i j).1 (JT i).1 (JT j).1 ET.1
    (fun z Zr R=>(jr i z Zr R).1) (fun z Zr R=>(jr j z Zr R).1)
  have II (i j:Fin 2) := run i j Complex.imCLM (XT i).2 (BT i j).2 (JT i).2 (JT j).2 ET.2
    (fun z Zr R=>(jr i z Zr R).2) (fun z Zr R=>(jr j z Zr R).2)
  exact ⟨fun i=>⟨(RR i i).1,(II i i).1⟩,
    fun i=>⟨(RR i i).2.2.1,(II i i).2.2.1⟩,
    fun i j=>⟨(RR i j).2.2.2,(II i j).2.2.2⟩⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_same_closed_Maxwell_screen_advance
