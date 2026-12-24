import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_SCALE_PRICE_FROM_SAME_ERNST_ROWS_R2
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_ALL_ORDER_COMPACT_CHAIN_R4

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

abbrev ActualOuterErnstAnnularData := ((ℝ×ℝ)×(ℝ×ℝ))×ℝ

def actualOuterAnnularErnstScaleSquare (a : ActualOuterErnstAnnularData) : ℝ :=
  a.1.1.1^2+a.1.1.2^2+a.2^2*(a.1.2.1^2+a.1.2.2^2-1)

def actualOuterAnnularErnstLapseCeiling (a : ActualOuterErnstAnnularData) : ℝ :=
  a.1.1.1+a.2*(1-(a.1.2.1^2+a.1.2.2^2)/2)

def actualOuterAnnularErnstPressureFactors (a : ActualOuterErnstAnnularData) : ℝ×ℝ :=
  (Real.sqrt (actualOuterAnnularErnstScaleSquare a),
    Real.sqrt (actualOuterAnnularErnstScaleSquare a)/(2*actualOuterAnnularErnstLapseCeiling a))

/-- Exact C30R Λ/R and σ on the same four Ernst fields, in normalized
annular coordinates. This step spends no derivatives and does not
replace the original m or Λ. -/
theorem actualOuter_actual_ernst_annular_pressure_factors_read_same
    (R Λ m p b c d : ℝ) (R0 : 0<R) (Λ0 : 0≤Λ)
    (Λ2 : Λ^2=p^2+b^2+c^2+d^2-1) (mEq : m=p+1-(c^2+d^2)/2) :
    let a : ActualOuterErnstAnnularData := (((p/R,b/R),(c,d)),R⁻¹)
    actualOuterAnnularErnstScaleSquare a=(Λ/R)^2 ∧
      actualOuterAnnularErnstLapseCeiling a=m/R ∧
      actualOuterAnnularErnstPressureFactors a=(Λ/R,Λ/(2*m)) := by
  intro a
  have q : actualOuterAnnularErnstScaleSquare a=(Λ/R)^2 := by
    dsimp only [actualOuterAnnularErnstScaleSquare,a]
    field_simp [R0.ne']
    nlinarith only [Λ2]
  have Q : actualOuterAnnularErnstLapseCeiling a=m/R := by
    dsimp only [actualOuterAnnularErnstLapseCeiling,a]
    rw [mEq]
    field_simp [R0.ne']
    ; ring
  refine ⟨q,Q,?_⟩
  unfold actualOuterAnnularErnstPressureFactors
  rw [q,Q,Real.sqrt_sq (div_nonneg Λ0 R0.le)]
  congr 1
  by_cases m0 : m=0
  · simp [m0]
  · field_simp [R0.ne',m0]

/-- Uniform annular parameter chamber: these factors are smooth with
strictly positive original Λ² and m. Their compact Fréchet constants
are paid at real finite dimensional arguments, prior to the graph. -/
theorem actualOuter_actual_ernst_pressure_factor_room_smooth :
    let O := {a : ActualOuterErnstAnnularData |
      0<actualOuterAnnularErnstScaleSquare a ∧ 0<actualOuterAnnularErnstLapseCeiling a}
    IsOpen O ∧ ContDiffOn ℝ ∞ actualOuterAnnularErnstPressureFactors O := by
  intro O
  let p := fun a : ActualOuterErnstAnnularData=>a.1.1.1
  let b := fun a : ActualOuterErnstAnnularData=>a.1.1.2
  let c := fun a : ActualOuterErnstAnnularData=>a.1.2.1
  let d := fun a : ActualOuterErnstAnnularData=>a.1.2.2
  have P : ContDiff ℝ ∞ p := contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have B : ContDiff ℝ ∞ b := contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have C : ContDiff ℝ ∞ c := contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have D : ContDiff ℝ ∞ d := contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have R : ContDiff ℝ ∞ (Prod.snd : ActualOuterErnstAnnularData→ℝ) := contDiff_snd
  have Q : ContDiff ℝ ∞ actualOuterAnnularErnstScaleSquare :=
    ((P.pow 2).add (B.pow 2)).add ((R.pow 2).mul (((C.pow 2).add (D.pow 2)).sub contDiff_const))
  have F : ContDiff ℝ ∞ actualOuterAnnularErnstLapseCeiling :=
    P.add (R.mul (contDiff_const.sub (((C.pow 2).add (D.pow 2)).div_const 2)))
  have Oo : IsOpen O := (isOpen_lt continuous_const Q.continuous).inter (isOpen_lt continuous_const F.continuous)
  have L : ContDiffOn ℝ ∞ (fun a=>Real.sqrt (actualOuterAnnularErnstScaleSquare a)) O :=
    Q.contDiffOn.sqrt (fun a A=>A.1.ne')
  exact ⟨Oo,L.prodMk (L.div (contDiffOn_const.mul F.contDiffOn)
    (fun a A=>mul_ne_zero (by norm_num) A.2.ne'))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_actual_ernst_annular_pressure_factors_read_same
#print axioms EMClassification.Tod4.actualOuter_actual_ernst_pressure_factor_room_smooth
