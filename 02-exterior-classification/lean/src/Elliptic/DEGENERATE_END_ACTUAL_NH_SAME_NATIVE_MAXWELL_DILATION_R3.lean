import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_NATIVE_DILATION_R3
import TOD2_CORNER_GNC_ACTUAL_RADIAL_FACTOR_SMOOTH_R5
import TOD4_DEGENERATE_END_ACTUAL_NH_TRUE_MAXWELL_RAISED_RADIAL_R3

/-! The surviving time-angular slot of the blown-up physical
Faraday form is fixed by the actual source-free equation on
the original sheet. Its sign is fixed by the original 01 slot. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix WedgeEdge
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNH_same_original_closed_F_fixes_first_angular_radial_word
    (F : Cov2) (x : SpaceTimeModel) (a : Ix4)
    (closed : exteriorDerivative F x 0 1 a=0)
    (stat : chartPartial (fun z=>F z 1 a) x 0=0)
    (alt : (fun z=>F z a 0)=ᶠ[𝓝 x] (fun z=> -F z 0 a)) :
    chartPartial (fun z=>F z 0 a) x 1=chartPartial (fun z=>F z 0 1) x a := by
  have n : chartPartial (fun z=>F z a 0) x 1= -chartPartial (fun z=>F z 0 a) x 1 := by
    unfold chartPartial
    rw [alt.fderiv_eq]
    change fderiv ℝ (-(fun z=>F z 0 a)) x (eAxis 1)=_
    rw [fderiv_neg]
    rfl
  change chartPartial (fun z=>F z 1 a) x 0+
    chartPartial (fun z=>F z a 0) x 1+chartPartial (fun z=>F z 0 1) x a=0 at closed
  rw [stat,n,zero_add] at closed
  linarith only [closed]

theorem actualNH_same_original_F_time_angular_keeps_exact_quotient
    (F : Cov2) (O : Set SpaceTimeModel) (o : IsOpen O)
    (a : Fin 2) (ε : ℝ) (E : ε≠0) (x : SpaceTimeModel)
    (C : ContDiffOn ℝ ∞ (fun z=>F z 0 (actualNHScreenIx a)) O)
    (V : ∀ z∈O,axisRead 1 z=0→F z 0 (actualNHScreenIx a)=0)
    (S : MapsTo (gncActualRadialSegment (actualNHDilation ε x)) (Icc (0:ℝ) 1) O) :
    actualCoordinatePull (actualNHDilation ε) F x 0 (actualNHScreenIx a)=
      axisRead 1 x*gncActualNormalizedRadialQuotient (fun z=>F z 0 (actualNHScreenIx a))
        (actualNHDilation ε x) := by
  have R := (actualNH_same_native_dilation_axis_reads ε x).2.1
  have fact := gnc_actual_same_sheet_vanishing_gives_radial_factor
    (fun z=>F z 0 (actualNHScreenIx a)) O o (C.of_le (by simp)) V (actualNHDilation ε x) S
  rw [actualNH_same_native_dilation_covariant_two_slots]
  change F (actualNHDilation ε x) 0 (actualNHScreenIx a)=_ at fact
  rw [fact,R]
  have H : actualNHDilationWeights ε (actualNHScreenIx a)=1 := by
    fin_cases a <;> rfl
  have K : ε⁻¹*ε=1 := inv_mul_cancel₀ E
  rw [H,mul_one,show actualNHDilationWeights ε 0=ε⁻¹ from rfl,←mul_assoc,←mul_assoc,K,one_mul]

theorem actualNH_same_original_F_surviving_01_screen_and_radial_slots
    (F : Cov2) (ε : ℝ) (E : ε≠0) (x : SpaceTimeModel) (a b : Fin 2) :
    let J := actualCoordinatePull (actualNHDilation ε) F
    let y := actualNHDilation ε x
    J x 0 1=F y 0 1 ∧ J x (actualNHScreenIx a) (actualNHScreenIx b)=F y (actualNHScreenIx a) (actualNHScreenIx b) ∧
      J x 1 (actualNHScreenIx a)=ε*F y 1 (actualNHScreenIx a) := by
  intro J y
  have Ha : actualNHDilationWeights ε (actualNHScreenIx a)=1 := by fin_cases a <;> rfl
  have Hb : actualNHDilationWeights ε (actualNHScreenIx b)=1 := by fin_cases b <;> rfl
  refine ⟨?_,?_,?_⟩
  · change actualCoordinatePull (actualNHDilation ε) F x 0 1=F y 0 1
    rw [actualNH_same_native_dilation_covariant_two_slots]
    change ε⁻¹*F y 0 1*ε=F y 0 1
    field_simp [E]
  · change actualCoordinatePull (actualNHDilation ε) F x (actualNHScreenIx a) (actualNHScreenIx b)=_
    rw [actualNH_same_native_dilation_covariant_two_slots,Ha,Hb,one_mul,mul_one]
  · change actualCoordinatePull (actualNHDilation ε) F x 1 (actualNHScreenIx a)=_
    rw [actualNH_same_native_dilation_covariant_two_slots,Ha,mul_one]
    rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_original_closed_F_fixes_first_angular_radial_word
#print axioms EMClassification.Tod4.actualNH_same_original_F_time_angular_keeps_exact_quotient
#print axioms EMClassification.Tod4.actualNH_same_original_F_surviving_01_screen_and_radial_slots
