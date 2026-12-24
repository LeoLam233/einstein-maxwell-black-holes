import TOD2_CORNER_GNC_ACTUAL_SAME_COMPLEX_NATIVE_Y_R3
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_MAXWELL_FIRST_UNKNOWN_R2

/-! Apply the verified periodic first-unknown theorem to the
one actual closed complex physical Faraday and its actual GNC
screen shifts. No fictitious Y, star or source remains. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1700000 in
theorem gnc_original_actual_periodic_Maxwell_same_physical_first_unknown
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ) (P κ:ℝ) (P0:0<P)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:SpaceTimeModel→GMat)
    (Z : SpaceTimeModel→Two)
    (sameZ : Z=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F)
    (FP:∀z∈O,∀ i j:Ix4,F z j i= -F z i j)
    (Pp:∀z∈O,0<p z) (det0:∀z∈O,0<gncScreenDet (p z) (q z) (s z))
    (Zsk:∀z∈O,skew (Z z))
    (ZD:∀z∈O,∀ i j,DifferentiableAt ℝ (fun w=>Z w i j) z)
    (closed:∀z∈O,dTwo (dChartTwo Z z)=0)
    (PZ:∀z∈O,Z (z+P • eAxis 0)=Z z)
    (FT:gncActualTimeFlatOrder O n f₁)
    (HT₂:gncActualTimeFlatOrder O (n+1) h₂) (HT₃:gncActualTimeFlatOrder O (n+1) h₃)
    (TP:gncActualTimeFlatOrder O (n+1) p) (TQ:gncActualTimeFlatOrder O (n+1) q)
    (TS:gncActualTimeFlatOrder O (n+1) s)
    (XT:∀i:Fin 2,gncActualTimeFlatOrder O (n+1) (fun z=>(Z z 0 (gncOriginalScreenAxis i)).re) ∧
      gncActualTimeFlatOrder O (n+1) (fun z=>(Z z 0 (gncOriginalScreenAxis i)).im))
    (JT:∀i:Fin 2,gncActualTimeFlatOrder O n (fun z=>(Z z 1 (gncOriginalScreenAxis i)).re) ∧
      gncActualTimeFlatOrder O n (fun z=>(Z z 1 (gncOriginalScreenAxis i)).im))
    (BT:∀i:Fin 2,∀ j:Ix4,j=2∨j=3→
      gncActualTimeFlatOrder O (n+1) (fun z=>(Z z j (gncOriginalScreenAxis i)).re) ∧
      gncActualTimeFlatOrder O (n+1) (fun z=>(Z z j (gncOriginalScreenAxis i)).im))
    (ET:gncActualTimeFlatOrder O (n+1) (fun z=>(Z z 0 1).re) ∧
      gncActualTimeFlatOrder O (n+1) (fun z=>(Z z 0 1).im))
    (X0:∀z∈O,axisRead 1 z=0→∀i:Fin 2,Z z 0 (gncOriginalScreenAxis i)=0)
    (x:SpaceTimeModel) (xO:∀t:ℝ,x+t • eAxis 0∈O) (xR:∀t:ℝ,axisRead 1 (x+t • eAxis 0)=0) :
    gncActualComplexDotJet n (fun z i=>Z z 1 (gncOriginalScreenAxis i)) x=0 ∧
    gncActualComplexDotJet (n+1) (gncOriginalWrittenGNCY κ f₁ h₂ h₃ p q s F) x=0 := by
  let a:=gncOriginalScreenAxis
  let X:=fun z i=>Z z 0 (a i)
  let J:=fun z i=>Z z 1 (a i)
  let E:=fun z (_:Fin 2)=>Z z 0 1
  let Y:=gncOriginalWrittenGNCY κ f₁ h₂ h₃ p q s F
  let L:=gncOriginalComplexScreenRemainder f₁ h₂ h₃ p q s Z
  have Cost := gnc_original_both_complex_native_remainder_words_cost O o n f₁ h₂ h₃ p q s Z
    (fun z hz=>(det0 z hz).ne') FT HT₂ HT₃ TP TQ TS JT BT
  have H (z:SpaceTimeModel) (hz:z∈O) :
      gncNullCutComplexStar (p z) (q z) (s z) (J z)=Complex.I • J z ∧
      gncNullCutComplexStar (p z) (q z) (s z) (Y z)=(-Complex.I) • Y z := by
    simpa only [J,Y,a,sameZ] using
      gnc_original_physical_J_Y_same_helicity κ f₁ h₂ h₃ p q s F z (Pp z hz) (det0 z hz) (FP z hz)
  have R (z:SpaceTimeModel) (hz:z∈O) (i:Fin 2) :=
    gnc_original_same_physical_complex_Maxwell_closure_reads_two_real_rows Z z
      ((show ∀ᶠ w in 𝓝 z,w∈O from o.mem_nhds hz).mono Zsk) (ZD z hz) (closed z hz) i
  exact gnc_actual_periodic_physical_Maxwell_first_unknown_zero O o n P κ P0 p q s
    TP TQ TS det0 a gnc_original_screen_axis_ne_radial X J Y E L XT JT (fun _=>ET) Cost.1
    X0 Cost.2 (fun z hz=>(H z hz).1) (fun z hz=>(H z hz).2)
    (fun z hz=>by unfold J;rw [PZ z hz])
    (fun z hz i=>(R z hz i).1) (fun z hz i=>(R z hz i).2)
    (fun z _ i=>by simpa only [X,J,Y,L,a,sameZ] using
      gnc_original_physical_Y_same_complex_native_remainder κ f₁ h₂ h₃ p q s F z i)
    x xO xR

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_original_actual_periodic_Maxwell_same_physical_first_unknown
