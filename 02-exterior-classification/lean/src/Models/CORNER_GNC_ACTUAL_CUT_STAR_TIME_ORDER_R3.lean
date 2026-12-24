import TOD2_CORNER_GNC_ACTUAL_MAXWELL_DOT_JET_PRODUCT_R2
import TOD2_CORNER_GNC_ACTUAL_COMPLEX_NULL_SCREEN_HELICITY_R5

/-! Time order of the actual nonorthogonal cut Hodge operator.
The positive determinant, its positive square root and the
same cofactors are retained, including the off-diagonal one. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.StationaryRicci
open EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_time_flat_sqrt
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (F:gncActualTimeFlatOrder O n f) (P:∀x∈O,0<f x) :
    gncActualTimeFlatOrder O n (fun z=>Real.sqrt (f z)) := by
  have G := F.1.sqrt (fun x hx=>(P x hx).ne')
  let b := fun z=>((2:ℝ)*Real.sqrt (f z))⁻¹
  have B : ContDiffOn ℝ ∞ b O := by
    intro x hx
    have C : ContDiffAt ℝ ∞ (fun z=>(2:ℝ)*Real.sqrt (f z)) x :=
      ((contDiffOn_const.mul G).contDiffAt (o.mem_nhds hx))
    have U : ContDiffAt ℝ ∞ (fun z=>(1:ℝ)/(2*Real.sqrt (f z))) x := contDiffAt_const.div C
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (P x hx)).ne')
    simpa only [b,one_div] using (show ContDiffAt ℝ ∞ (fun z=>(1:ℝ)/(2*Real.sqrt (f z))) x from U).contDiffWithinAt
  have E : EqOn (gncActualTimePartial (fun z=>Real.sqrt (f z)))
      (b*gncActualTimePartial f) O := by
    intro x hx
    have A := ((F.1.contDiffAt (o.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have D := (Real.hasDerivAt_sqrt (x:=f x) (P x hx).ne').hasFDerivAt.comp x A
    unfold gncActualTimePartial chartPartial
    change fderiv ℝ (fun z=>Real.sqrt (f z)) x (eAxis 0)=b x*(fderiv ℝ f x (eAxis 0))
    change HasFDerivAt (fun z=>Real.sqrt (f z)) _ x at D
    rw [D.fderiv]
    simp [b,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_div,mul_comm]
  exact ⟨G,gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o E n
    (gnc_actual_real_sheet_left_smooth_multiplier_filtration _ _ O o n B
      (gnc_actual_smooth_partial_on_open _ O o F.1 0) F.2)⟩

def gncActualCutStarCoeff (p q s:ℝ) (i j:Fin 2) : ℝ :=
  (Real.sqrt (gncScreenDet p q s)/gncScreenDet p q s) *
    (!![q,-p;s,-q] : Fin 2→Fin 2→ℝ) i j

theorem gnc_actual_cut_star_reads_two_coefficients
    (p q s:ℝ) (U:Fin 2→ℝ) (i:Fin 2) :
    gncNullCutStar p q s U i=
      gncActualCutStarCoeff p q s i 0 * U 0+gncActualCutStarCoeff p q s i 1 * U 1 := by
  fin_cases i <;> simp [gncNullCutStar,gncActualCutStarCoeff,Matrix.cons_val_zero] <;> ring

theorem gnc_actual_cut_star_coeff_time_order
    (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (p q s:SpaceTimeModel→ℝ) (P:gncActualTimeFlatOrder O n p)
    (Q:gncActualTimeFlatOrder O n q) (S:gncActualTimeFlatOrder O n s)
    (D:∀x∈O,0<gncScreenDet (p x) (q x) (s x)) (i j:Fin 2) :
    gncActualTimeFlatOrder O n (fun x=>gncActualCutStarCoeff (p x) (q x) (s x) i j) := by
  let d := fun x=>gncScreenDet (p x) (q x) (s x)
  have DT : gncActualTimeFlatOrder O n d := by
    simpa only [d,gncScreenDet,pow_two] using gnc_actual_time_flat_sub _ _ O o n
      (gnc_actual_time_flat_mul _ _ O o n P S) (gnc_actual_time_flat_mul _ _ O o n Q Q)
  have A : gncActualTimeFlatOrder O n (fun x=>Real.sqrt (d x)/d x) := by
    simpa only [div_eq_mul_inv] using gnc_actual_time_flat_mul _ _ O o n
      (gnc_actual_time_flat_sqrt d O o n DT D)
      (gnc_actual_time_flat_inv d O o n DT (fun x hx=>(D x hx).ne'))
  have np : gncActualTimeFlatOrder O n (fun x=> -p x) := by
    simpa only [zero_sub] using gnc_actual_time_flat_sub _ _ O o n (gnc_actual_time_flat_const O n 0) P
  have nq : gncActualTimeFlatOrder O n (fun x=> -q x) := by
    simpa only [zero_sub] using gnc_actual_time_flat_sub _ _ O o n (gnc_actual_time_flat_const O n 0) Q
  have H : gncActualTimeFlatOrder O n
      (fun x=>(!![q x,-p x;s x,-q x] : Fin 2→Fin 2→ℝ) i j) := by
    fin_cases i <;> fin_cases j
    · exact Q
    · exact np
    · exact S
    · exact nq
  exact gnc_actual_time_flat_mul _ _ O o n A H

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_time_flat_sqrt
#print axioms EMClassification.WedgeEdge.gnc_actual_cut_star_reads_two_coefficients
#print axioms EMClassification.WedgeEdge.gnc_actual_cut_star_coeff_time_order
