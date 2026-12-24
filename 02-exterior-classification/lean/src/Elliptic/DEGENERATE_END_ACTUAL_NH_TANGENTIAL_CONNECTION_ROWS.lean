import TOD4_DEGENERATE_END_ACTUAL_NH_ANGULAR_RADIAL_CONNECTION_R2

/-! Exact true angular Christoffel rows before taking r=0.
In particular the off-sheet angular block is the intrinsic
same screen connection, so its angular jets need no tracing
through an abstract replacement field. -/
namespace EMClassification.Tod4
open Set Function Matrix EMClassification.WedgeEdge
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNHScreenChristoffel
    (a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel) (k i j : Fin 2) : ℝ :=
  (∑ l : Fin 2,actualNHScreenInverse a b c x k l*actualNHActualScreenLowerConnection a b c x l i j)/2

theorem actualNH_true_upper_screen_connection_generic_slots
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0)
    (k : Fin 2) (i j : Ix4) :
    let g := actualNHTailMetric ellV h₁ h₂ a b c
    christoffel g x (actualNHScreenIx k) i j=
      (-((g x)⁻¹) (actualNHScreenIx k) 1*chartPartial (fun z=>g z i j) x 1+
      ∑ l : Fin 2,actualNHScreenInverse a b c x k l*gncActualConnectionLowerTerm
        g x (actualNHScreenIx l) i j)/2 := by
  intro g
  have R (i j : Ix4) : chartPartial (fun z=>g z 1 j) x i=0 :=
    gnc_written_radial_row_derivative_zero _ _ _ _ _ _ x i j
  have H : ((g x)⁻¹) (actualNHScreenIx k) 0=0 := by
    have I : (g x)⁻¹=gncInvMat (axisRead 1 x*(axisRead 1 x*ellV x))
        (axisRead 1 x*h₁ x) (axisRead 1 x*h₂ x) (a x) (b x) (c x) :=
      gnc_true_matrix_inverse _ _ _ _ _ _ d
    rw [I]
    fin_cases k <;> rfl
  have U (l : Fin 2) : ((g x)⁻¹) (actualNHScreenIx k) (actualNHScreenIx l)=
      actualNHScreenInverse a b c x k l :=
    actualNH_same_written_Gaussian_inverse_screen_block ellV h₁ h₂ a b c x d k l
  have u₂ : ((g x)⁻¹) (actualNHScreenIx k) 2=actualNHScreenInverse a b c x k 0 := U 0
  have u₃ : ((g x)⁻¹) (actualNHScreenIx k) 3=actualNHScreenInverse a b c x k 1 := U 1
  unfold christoffel
  rw [Fin.sum_univ_four,Fin.sum_univ_two,H,u₂,u₃]
  have s₀ : actualNHScreenIx 0=2 := rfl
  have s₁ : actualNHScreenIx 1=3 := rfl
  simp only [zero_mul,zero_add,R,gncActualConnectionLowerTerm,s₀,s₁,add_zero,zero_sub]
  ring

theorem actualNH_true_screen_connection_is_exact_intrinsic
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0) (k i j : Fin 2)
    (radial : chartPartial (fun z=>actualNHScreenCov a b c z i j) x 1=0) :
    christoffel (actualNHTailMetric ellV h₁ h₂ a b c) x (actualNHScreenIx k)
      (actualNHScreenIx i) (actualNHScreenIx j)=actualNHScreenChristoffel a b c x k i j := by
  rw [actualNH_true_upper_screen_connection_generic_slots ellV h₁ h₂ a b c x d k]
  rw [actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c i j,radial,mul_zero,zero_add]
  unfold actualNHScreenChristoffel
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  unfold gncActualConnectionLowerTerm actualNHActualScreenLowerConnection
  rw [actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c l j,
    actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c l i,
    actualNH_same_written_screen_equals_native_block ellV h₁ h₂ a b c i j]

theorem actualNH_true_upper_screen_time_radial_is_raised_same_h
    (ellV h₁ h₂ a b c : SpaceTimeModel→ℝ) (x : SpaceTimeModel)
    (d : gncScreenDet (a x) (b x) (c x)≠0) (k : Fin 2)
    (dh : ∀ i,DifferentiableAt ℝ (actualNHScreenOneForm h₁ h₂ i) x)
    (rd : ∀ i,chartPartial (actualNHScreenOneForm h₁ h₂ i) x 1=0) :
    christoffel (actualNHTailMetric ellV h₁ h₂ a b c) x (actualNHScreenIx k) 1 0=
      (∑ l : Fin 2,actualNHScreenInverse a b c x k l*actualNHScreenOneForm h₁ h₂ l x)/2 := by
  let g := actualNHTailMetric ellV h₁ h₂ a b c
  have rad : chartPartial (fun z=>g z 1 0) x 1=0 :=
    gnc_written_radial_row_derivative_zero _ _ _ _ _ _ x 1 0
  change christoffel g x (actualNHScreenIx k) 1 0=_
  rw [actualNH_true_upper_screen_connection_generic_slots ellV h₁ h₂ a b c x d k,rad,mul_zero,zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  unfold gncActualConnectionLowerTerm
  change actualNHScreenInverse a b c x k l*
      (chartPartial (fun z=>g z (actualNHScreenIx l) 0) x 1+
       chartPartial (fun z=>g z (actualNHScreenIx l) 1) x 0-
       chartPartial (fun z=>g z 1 0) x (actualNHScreenIx l))=_
  have r₁ : chartPartial (fun z=>g z (actualNHScreenIx l) 1) x 0=0 :=
    gnc_written_radial_column_derivative_zero _ _ _ _ _ _ x 0 (actualNHScreenIx l)
  have r₂ : chartPartial (fun z=>g z 1 0) x (actualNHScreenIx l)=0 :=
    gnc_written_radial_row_derivative_zero _ _ _ _ _ _ x (actualNHScreenIx l) 0
  have sym : (fun z=>g z (actualNHScreenIx l) 0)=(fun z=>g z 0 (actualNHScreenIx l)) := by
    fin_cases l <;> rfl
  rw [r₁,r₂,add_zero,sub_zero,sym,
    actualNH_same_written_time_screen_coefficient ellV h₁ h₂ a b c l,
    actualNH_same_written_radial_factor_partial _ _ _ (dh l),rd l]
  simp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_true_upper_screen_connection_generic_slots
#print axioms EMClassification.Tod4.actualNH_true_screen_connection_is_exact_intrinsic
#print axioms EMClassification.Tod4.actualNH_true_upper_screen_time_radial_is_raised_same_h