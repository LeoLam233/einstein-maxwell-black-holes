import TOD2_CORNER_GNC_ACTUAL_SAME_FARADAY_SCREEN_SLOTS_R2

/-! The complex physical null screen has the same explicit r and
r² remainder as each real Maxwell slot. The top radial estimates
therefore apply without auxiliary tensor choices. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

def gncOriginalComplexScreenRemainder
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (Z:SpaceTimeModel→Two)
    (z:SpaceTimeModel) (i:Fin 2) : ℂ :=
  let a:=gncOriginalScreenAxis i
  let R:=fun L:ℂ→ℝ=>gncActualYTimeRemainderValue (axisRead 1 z)
    (f₁ z) (h₂ z) (h₃ z) (p z) (q z) (s z) (L (Z z 1 a)) (L (Z z 2 a)) (L (Z z 3 a))
  ⟨R Complex.re,R Complex.im⟩

theorem gnc_original_physical_Y_same_complex_native_remainder
    (κ:ℝ) (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:SpaceTimeModel→GMat)
    (z:SpaceTimeModel) (i:Fin 2) :
    let Z:=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F
    let a:=gncOriginalScreenAxis i
    gncOriginalWrittenGNCY κ f₁ h₂ h₃ p q s F z i=
      Z z 0 a+((axisRead 1 z*κ:ℝ):ℂ)*Z z 1 a+gncOriginalComplexScreenRemainder f₁ h₂ h₃ p q s Z z i := by
  intro Z a
  let r:=axisRead 1 z
  have MR := gnc_actual_same_Y_native_decomposition κ r (f₁ z) (h₂ z) (h₃ z) (p z) (q z) (s z)
    (Z z 0 a).re (Z z 1 a).re (Z z 2 a).re (Z z 3 a).re
  have MI := gnc_actual_same_Y_native_decomposition κ r (f₁ z) (h₂ z) (h₃ z) (p z) (q z) (s z)
    (Z z 0 a).im (Z z 1 a).im (Z z 2 a).im (Z z 3 a).im
  apply Complex.ext
  · fin_cases i <;>
      simp [Z,a,r,gncOriginalScreenAxis,gncOriginalWrittenGNCY,gncAmbientComplexY,
        gncOriginalComplexScreenRemainder,Complex.add_re,Complex.mul_re] at MR ⊢ <;>
      linear_combination MR
  · fin_cases i <;>
      simp [Z,a,r,gncOriginalScreenAxis,gncOriginalWrittenGNCY,gncAmbientComplexY,
        gncOriginalComplexScreenRemainder,Complex.add_im,Complex.mul_im] at MI ⊢ <;>
      linear_combination MI

theorem gnc_original_both_complex_native_remainder_words_cost
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (Z:SpaceTimeModel→Two)
    (D:∀x∈O,gncScreenDet (p x) (q x) (s x)≠0)
    (fT:gncActualTimeFlatOrder O n f₁)
    (T₂:gncActualTimeFlatOrder O (n+1) h₂) (T₃:gncActualTimeFlatOrder O (n+1) h₃)
    (TP:gncActualTimeFlatOrder O (n+1) p) (TQ:gncActualTimeFlatOrder O (n+1) q)
    (TS:gncActualTimeFlatOrder O (n+1) s)
    (JT:∀i:Fin 2,gncActualTimeFlatOrder O n (fun z=>(Z z 1 (gncOriginalScreenAxis i)).re) ∧
      gncActualTimeFlatOrder O n (fun z=>(Z z 1 (gncOriginalScreenAxis i)).im))
    (BT:∀i:Fin 2,∀ j:Ix4,j=2∨j=3→
      gncActualTimeFlatOrder O (n+1) (fun z=>(Z z j (gncOriginalScreenAxis i)).re) ∧
      gncActualTimeFlatOrder O (n+1) (fun z=>(Z z j (gncOriginalScreenAxis i)).im)) :
    let L:=gncOriginalComplexScreenRemainder f₁ h₂ h₃ p q s Z
    (∀ i:Fin 2,gncActualTimeFlatOrder O (n+2) (fun z=>(L z i).re) ∧
      gncActualTimeFlatOrder O (n+2) (fun z=>(L z i).im)) ∧
      ∀z∈O,axisRead 1 z=0→∀i:Fin 2,L z i=0 := by
  intro L
  refine ⟨fun i=>?_,fun z _ r i=>?_⟩
  · exact ⟨gnc_actual_same_Y_remainder_time_order O o n f₁ h₂ h₃ p q s _ _ _ D
      fT T₂ T₃ TP TQ TS (JT i).1 (BT i 2 (Or.inl rfl)).1 (BT i 3 (Or.inr rfl)).1,
    gnc_actual_same_Y_remainder_time_order O o n f₁ h₂ h₃ p q s _ _ _ D
      fT T₂ T₃ TP TQ TS (JT i).2 (BT i 2 (Or.inl rfl)).2 (BT i 3 (Or.inr rfl)).2⟩
  · unfold L gncOriginalComplexScreenRemainder gncActualYTimeRemainderValue
    apply Complex.ext <;> simp only [r,zero_mul,add_zero,Complex.zero_re,Complex.zero_im]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_original_physical_Y_same_complex_native_remainder
#print axioms EMClassification.WedgeEdge.gnc_original_both_complex_native_remainder_words_cost
