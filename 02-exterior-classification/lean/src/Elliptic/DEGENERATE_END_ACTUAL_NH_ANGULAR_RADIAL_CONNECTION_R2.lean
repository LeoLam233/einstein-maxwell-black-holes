import TOD4_DEGENERATE_END_ACTUAL_NH_NATIVE_SCREEN_INVERSE

/-! The actual upper-radial angular connection of the
near-horizon field contains the literal factor r. The
remaining coefficient is the symmetric screen derivative
of the unchanged original h. -/
namespace EMClassification.Tod4
open Set Function Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHScreenOneForm (h₁ h₂ : SpaceTimeModel→ℝ) (i : Fin 2) :
    SpaceTimeModel→ℝ := if i=0 then h₁ else h₂

def actualNHActualScreenLowerConnection
    (a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (k i j : Fin 2) : ℝ :=
    chartPartial (fun z=>actualNHScreenCov a b c z k j) x (actualNHScreenIx i)+
    chartPartial (fun z=>actualNHScreenCov a b c z k i) x (actualNHScreenIx j)-
    chartPartial (fun z=>actualNHScreenCov a b c z i j) x (actualNHScreenIx k)

theorem actualNH_same_written_time_screen_coefficient
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (j : Fin 2) :
    (fun x=>actualNHTailMetric ellV h₁ h₂ a b c x 0 (actualNHScreenIx j))=
      fun x=>axisRead 1 x*actualNHScreenOneForm h₁ h₂ j x := by
  fin_cases j <;> simp [actualNHTailMetric,actualNHScreenIx,actualNHScreenOneForm,gncWrittenMetric,gncMetricMat]

theorem actualNH_true_upper_radial_screen_connection_is_radial_covariant_sym
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0)
    (dh : ∀ i,DifferentiableAt ℝ (actualNHScreenOneForm h₁ h₂ i) x)
    (time : ∀ i j,chartPartial (fun z=>actualNHScreenCov a b c z i j) x 0=0)
    (radial : ∀ i j,chartPartial (fun z=>actualNHScreenCov a b c z i j) x 1=0)
    (i j : Fin 2) :
    let g := actualNHTailMetric ellV h₁ h₂ a b c
    let h := actualNHScreenOneForm h₁ h₂
    christoffel g x 1 (actualNHScreenIx i) (actualNHScreenIx j)=axisRead 1 x*
      ((chartPartial (h j) x (actualNHScreenIx i)+chartPartial (h i) x (actualNHScreenIx j)-
      ∑ k : Fin 2,(∑ l : Fin 2,actualNHScreenInverse a b c x k l*h l x)*
        actualNHActualScreenLowerConnection a b c x k i j)/2) := by
  intro g h
  have rad : chartPartial (fun z=> g z (actualNHScreenIx i) (actualNHScreenIx j)) x 1=0 := by
    rw [show (fun z=>g z (actualNHScreenIx i) (actualNHScreenIx j))=
      (fun z=>actualNHScreenCov a b c z i j) from actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c i j]
    exact radial i j
  have time₀ : gncActualConnectionLowerTerm g x 0 (actualNHScreenIx i) (actualNHScreenIx j)=
      axisRead 1 x*(chartPartial (h j) x (actualNHScreenIx i)+chartPartial (h i) x (actualNHScreenIx j)) := by
    unfold gncActualConnectionLowerTerm
    rw [show (fun z=>g z 0 (actualNHScreenIx j))=(fun z=>axisRead 1 z*h j z) from
      actualNH_same_written_time_screen_coefficient ellV h₁ h₂ a b c j,
      show (fun z=>g z 0 (actualNHScreenIx i))=(fun z=>axisRead 1 z*h i z) from
        actualNH_same_written_time_screen_coefficient ellV h₁ h₂ a b c i,
      show (fun z=>g z (actualNHScreenIx i) (actualNHScreenIx j))=
        (fun z=>actualNHScreenCov a b c z i j) from actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c i j,
      time i j,actualNH_same_written_radial_factor_partial _ _ _ (dh j),
      actualNH_same_written_radial_factor_partial _ _ _ (dh i)]
    have s (k : Fin 2) : actualNHScreenIx k≠1 := by fin_cases k <;> decide
    simp only [s,ite_false,zero_mul,zero_add,sub_zero]
    ring
  have ang (k : Fin 2) :
      gncActualConnectionLowerTerm g x (actualNHScreenIx k) (actualNHScreenIx i) (actualNHScreenIx j)=
        actualNHActualScreenLowerConnection a b c x k i j := by
    unfold gncActualConnectionLowerTerm actualNHActualScreenLowerConnection
    rw [show (fun z=>g z (actualNHScreenIx k) (actualNHScreenIx j))=_
      from actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c k j,
        show (fun z=>g z (actualNHScreenIx k) (actualNHScreenIx i))=_
      from actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c k i,
        show (fun z=>g z (actualNHScreenIx i) (actualNHScreenIx j))=_
      from actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c i j]
  have R := gnc_written_true_upper_radial_connection (fun x=>axisRead 1 x*(axisRead 1 x*ellV x))
      (fun x=>axisRead 1 x*h₁ x) (fun x=>axisRead 1 x*h₂ x) a b c x d (actualNHScreenIx i) (actualNHScreenIx j)
  change christoffel g x 1 (actualNHScreenIx i) (actualNHScreenIx j)=
    (gncActualConnectionLowerTerm g x 0 (actualNHScreenIx i) (actualNHScreenIx j)-
      ((g x)⁻¹) 1 1*chartPartial (fun z=>g z (actualNHScreenIx i) (actualNHScreenIx j)) x 1+
      ((g x)⁻¹) 1 (actualNHScreenIx 0)*
        gncActualConnectionLowerTerm g x (actualNHScreenIx 0) (actualNHScreenIx i) (actualNHScreenIx j)+
      ((g x)⁻¹) 1 (actualNHScreenIx 1)*
        gncActualConnectionLowerTerm g x (actualNHScreenIx 1) (actualNHScreenIx i) (actualNHScreenIx j))/2 at R
  have f (k : Fin 2) : ((g x)⁻¹) 1 (actualNHScreenIx k)=
      -(axisRead 1 x)*(∑ l : Fin 2,actualNHScreenInverse a b c x k l*h l x) := by
    rw [actualNH_same_written_Gaussian_mixed_inverse_radial_factor ellV h₁ h₂ a b c x d k]
    simp [Fin.sum_univ_two,h,actualNHScreenOneForm]
  rw [R,time₀,rad,ang 0,ang 1,f 0,f 1]
  simp only [Fin.sum_univ_two]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_written_time_screen_coefficient
#print axioms EMClassification.Tod4.actualNH_true_upper_radial_screen_connection_is_radial_covariant_sym
