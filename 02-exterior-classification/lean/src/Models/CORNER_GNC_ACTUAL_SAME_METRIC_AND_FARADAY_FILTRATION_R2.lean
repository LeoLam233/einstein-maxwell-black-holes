import TOD2_CORNER_GNC_ACTUAL_MAXWELL_SCREEN_ADVANCE_AFTER_PERIOD_R2
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_GAMMA_ONE_MORE_JET_R3
import TOD2_CORNER_GNC_ACTUAL_RADIAL_EINSTEIN_KILLS_SHIFT_WORD_R5

/-! Literal assembly into all entries of the same physical metric
and real Faraday. The radial factors are retained; the covariant
Maxwell stress uses no stronger order than the true components. -/
namespace EMClassification.WedgeEdge
open Set Filter Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem gnc_actual_complex_time_flat_from_same_skew_table
    (Z:SpaceTimeModel→Two) (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (Zsk:∀z∈O,skew (Z z))
    (E:gncActualComplexTimeFlatOrder O m (fun z=>Z z 0 1))
    (Xa:gncActualComplexTimeFlatOrder O m (fun z=>Z z 0 2))
    (Xb:gncActualComplexTimeFlatOrder O m (fun z=>Z z 0 3))
    (Ja:gncActualComplexTimeFlatOrder O m (fun z=>Z z 1 2))
    (Jb:gncActualComplexTimeFlatOrder O m (fun z=>Z z 1 3))
    (B:gncActualComplexTimeFlatOrder O m (fun z=>Z z 2 3)) :
    ∀i j:Ix4,gncActualComplexTimeFlatOrder O m (fun z=>Z z i j) := by
  have diag (i:Ix4) : gncActualComplexTimeFlatOrder O m (fun z=>Z z i i) := by
    have R : ∀ z∈O,Z z i i=0 := fun z Zr=>by linear_combination (1/2:ℂ)*(Zsk z Zr i i)
    exact ⟨gnc_actual_time_flat_congr_open O o m _ (fun _=>0)
      (fun z Zr=>by change (Z z i i).re=0;rw [R z Zr,Complex.zero_re]) (gnc_actual_time_flat_const O m 0),
      gnc_actual_time_flat_congr_open O o m _ (fun _=>0)
      (fun z Zr=>by change (Z z i i).im=0;rw [R z Zr,Complex.zero_im]) (gnc_actual_time_flat_const O m 0)⟩
  have neg (u:SpaceTimeModel→ℝ) (U:gncActualTimeFlatOrder O m u) :
      gncActualTimeFlatOrder O m (fun z=> -u z) := by
    simpa only [zero_sub] using gnc_actual_time_flat_sub (fun _=>0) u O o m
      (gnc_actual_time_flat_const O m 0) U
  have flip (i j:Ix4) (H:gncActualComplexTimeFlatOrder O m (fun z=>Z z i j)) :
      gncActualComplexTimeFlatOrder O m (fun z=>Z z j i) := by
    refine ⟨gnc_actual_time_flat_congr_open O o m _ _ ?_ (neg _ H.1),
      gnc_actual_time_flat_congr_open O o m _ _ ?_ (neg _ H.2)⟩
    · intro z Zr
      change (Z z j i).re= -(Z z i j).re
      rw [Zsk z Zr j i,Complex.neg_re]
    · intro z Zr
      change (Z z j i).im= -(Z z i j).im
      rw [Zsk z Zr j i,Complex.neg_im]
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact diag _ | exact E | exact Xa | exact Xb | exact Ja | exact Jb | exact B |
      exact flip _ _ E | exact flip _ _ Xa | exact flip _ _ Xb |
      exact flip _ _ Ja | exact flip _ _ Jb | exact flip _ _ B

theorem gnc_actual_same_physical_real_Faraday_from_complex_flat
    (O:Set SpaceTimeModel) (m:ℕ) (κ:ℝ)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ) (F:SpaceTimeModel→GMat)
    (Z:SpaceTimeModel→Two) (sameZ:Z=gncOriginalWrittenGNCComplexPair κ f₁ h₂ h₃ p q s F)
    (Zt:∀i j:Ix4,gncActualComplexTimeFlatOrder O m (fun z=>Z z i j)) :
    ∀i j:Ix4,gncActualTimeFlatOrder O m (fun z=>F z i j) := by
  subst Z
  intro i j
  simpa only [gncOriginalWrittenGNCComplexPair,complexPhysicalPair,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using (Zt i j).1

theorem gnc_actual_same_Gaussian_metric_complete_filtration
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ) (κ:ℝ)
    (f₁ h₂ h₃ p q s:SpaceTimeModel→ℝ)
    (Tf:gncActualTimeFlatOrder O n f₁)
    (T₂:gncActualTimeFlatOrder O (n+1) h₂) (T₃:gncActualTimeFlatOrder O (n+1) h₃)
    (Tp:gncActualTimeFlatOrder O (n+2) p) (Tq:gncActualTimeFlatOrder O (n+2) q)
    (Ts:gncActualTimeFlatOrder O (n+2) s) :
    ∀i j:Ix4,gncActualTimeFlatOrder O (n+2)
      (fun z=>gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f₁ z) h₂ h₃ p q s z i j) := by
  have A : gncActualTimeFlatOrder O (n+2) (fun z=>axisRead 1 z*(-2*κ+axisRead 1 z*f₁ z)) :=
    gnc_actual_time_flat_radial_factor O o (n+1) _ (gnc_actual_time_flat_add _ _ O o (n+1)
      (gnc_actual_time_flat_const O (n+1) (-2*κ)) (gnc_actual_time_flat_radial_factor O o n f₁ Tf))
  have Da := gnc_actual_time_flat_radial_factor O o (n+1) h₂ T₂
  have Db := gnc_actual_time_flat_radial_factor O o (n+1) h₃ T₃
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [gncActualRadialMetric,gncWrittenMetric,gncMetricMat,
    Matrix.of_apply] <;>
    first | exact A | exact Da | exact Db | exact Tp | exact Tq | exact Ts |
      exact gnc_actual_time_flat_const O (n+2) 0 | exact gnc_actual_time_flat_const O (n+2) 1

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_complex_time_flat_from_same_skew_table
#print axioms EMClassification.WedgeEdge.gnc_actual_same_physical_real_Faraday_from_complex_flat
#print axioms EMClassification.WedgeEdge.gnc_actual_same_Gaussian_metric_complete_filtration

