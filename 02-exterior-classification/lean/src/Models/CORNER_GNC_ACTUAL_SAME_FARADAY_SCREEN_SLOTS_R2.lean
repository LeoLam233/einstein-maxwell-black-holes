import TOD2_CORNER_GNC_ACTUAL_MAXWELL_Y_NATIVE_REMAINDER
import TOD2_CORNER_GNC_ACTUAL_MAXWELL_REAL_READ_OF_CLOSURE_R3

/-! All screen readings in the leading Maxwell induction are
literal components of the same original signed complex dual pair.
The E needed in the closed row is the coordinate (0,1) slot
rather than the corrected E in the null frame. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

def gncOriginalScreenAxis (i:Fin 2) : Ix4 := if i=0 then 2 else 3

theorem gnc_original_screen_axis_ne_radial (i:Fin 2) : gncOriginalScreenAxis i≠1 := by
  fin_cases i <;> decide

def gncOriginalWrittenGNCComplexPair (κ:ℝ)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:SpaceTimeModel→GMat)
    (z:SpaceTimeModel) : Two :=
  let r:=axisRead 1 z
  complexPhysicalPair (F z)
    (physicalPointDual (gncMetricMat (r*(-2*κ+r*f₁ z)) (r*h₂ z) (r*h₃ z) (p z) (q z) (s z)) (F z) 1)

def gncOriginalWrittenGNCY (κ:ℝ)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:SpaceTimeModel→GMat)
    (z:SpaceTimeModel) : Fin 2→ℂ :=
  let r:=axisRead 1 z
  let a:=r*(-2*κ+r*f₁ z)
  let b:=r*h₂ z
  let c:=r*h₃ z
  let d:=gncScreenDet (p z) (q z) (s z)
  let b₂:=((q z)*c-(s z)*b)/d
  let b₃:=((q z)*b-(p z)*c)/d
  gncAmbientComplexY b₂ b₃ (-a-b*b₂-c*b₃) (gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F z)

theorem gnc_original_physical_Y_is_same_X_on_sheet (κ:ℝ)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:SpaceTimeModel→GMat)
    (z:SpaceTimeModel) (R:axisRead 1 z=0) (i:Fin 2) :
    gncOriginalWrittenGNCY κ f₁ h₂ h₃ p q s F z i=
      gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F z 0 (gncOriginalScreenAxis i) := by
  unfold gncOriginalWrittenGNCY
  rw [R]
  fin_cases i <;> simp [gncAmbientComplexY,gncOriginalScreenAxis]

theorem gnc_original_physical_J_Y_same_helicity (κ:ℝ)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:SpaceTimeModel→GMat)
    (z:SpaceTimeModel) (P:0<p z) (D:0<gncScreenDet (p z) (q z) (s z))
    (A:∀i j:Ix4,F z j i= -F z i j) :
    let Z:=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F z
    let J:=fun i=>Z 1 (gncOriginalScreenAxis i)
    let Y:=gncOriginalWrittenGNCY κ f₁ h₂ h₃ p q s F z
    gncNullCutComplexStar (p z) (q z) (s z) J=Complex.I • J ∧
      gncNullCutComplexStar (p z) (q z) (s z) Y=(-Complex.I) • Y := by
  intro Z J Y
  have E : J=gncAmbientComplexJ Z := by
    funext i
    fin_cases i <;> rfl
  rw [E]
  let r:=axisRead 1 z
  have H := gnc_actual_ambient_same_Maxwell_cut_helicities (r*(-2*κ+r*f₁ z))
     (r*h₂ z) (r*h₃ z) (p z) (q z) (s z) P D (F z) A
  exact ⟨H.1,H.2.1⟩

theorem gnc_original_same_physical_complex_Maxwell_closure_reads_two_real_rows
    (Z:SpaceTimeModel→Two) (z:SpaceTimeModel)
    (A:∀ᶠ w in 𝓝 z,skew (Z w)) (D:∀ i j,DifferentiableAt ℝ (fun w=>Z w i j) z)
    (C:dTwo (dChartTwo Z z)=0) (i:Fin 2) :
    let a:=gncOriginalScreenAxis i
    (chartPartial (fun w=>(Z w 0 a).re) z 1=
      gncActualTimePartial (fun w=>(Z w 1 a).re) z+chartPartial (fun w=>(Z w 0 1).re) z a) ∧
    (chartPartial (fun w=>(Z w 0 a).im) z 1=
      gncActualTimePartial (fun w=>(Z w 1 a).im) z+chartPartial (fun w=>(Z w 0 1).im) z a) := by
  exact ⟨gnc_actual_original_Faraday_real_radial_X Complex.reCLM Z z _ A D C,
    gnc_actual_original_Faraday_real_radial_X Complex.imCLM Z z _ A D C⟩

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_original_screen_axis_ne_radial
#print axioms EMClassification.WedgeEdge.gnc_original_physical_Y_is_same_X_on_sheet
#print axioms EMClassification.WedgeEdge.gnc_original_physical_J_Y_same_helicity
#print axioms EMClassification.WedgeEdge.gnc_original_same_physical_complex_Maxwell_closure_reads_two_real_rows
