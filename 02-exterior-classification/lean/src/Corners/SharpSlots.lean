import C30RSeat03SharpSmooth
import TOD4_HORIZONTAL_SHARP_INVERSE_R3

open Set Filter Function Metric Matrix
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
open Tod3.StationaryTransform
noncomputable section

def c30rAFTimeAxis : V4 := fun i=>if i=0 then 1 else 0

def c30rAFSharpUnit (s : ℝ) (i : Ix4) : ℝ := if i=0 then (2*s)/(1+s) else 1

/-- Original `horizontalSharpMetric`, in the positive-parameter constant
asymptotic time/length units. `A` is the physical conformal factor divided
by its limiting constant. -/
def c30rAFNormalizedSharpMatrix (s : ℝ) (g : R4) (U : ℂ) : R4 :=
  let v : C30RAFRankState := (s,(g 0 0+1,U))
  fun i j=>c30rAFSharpUnit s i*c30rAFSharpUnit s j*
    horizontalSharpMetric g c30rAFTimeAxis ((1-s)/(1+s)) (c30rAFSharpA v) i j

theorem c30r_AF_sharp_density_is_original_relative_factor
    (s : ℝ) (g : R4) (U : ℂ) (hs : 0<s) :
    let v : C30RAFRankState := (s,(g 0 0+1,U))
    let D := c30rAFSharpD v
    let q := c30rAFSharpQ v/(1+s)
    let qInf := (2*s)/(1+s)
    0<D → 0<q →
      c30rAFSharpA v=(D*(D/q)^(-(2/3):ℝ))/(s^2*(s^2/qInf)^(-(2/3):ℝ)) := by
  intro v D q qInf hD hq
  have s2 := sq_pos_of_pos hs
  have s1 : 0<1+s := by linarith only [hs]
  have s0 : 0<2*s := by positivity
  have qi : 0<qInf := div_pos s0 s1
  have rq : c30rAFSharpQ v/(2*s)=q/qInf := by dsimp only [q,qInf]; field_simp
  have xD := div_pos hD s2
  have xq := div_pos hq qi
  have aD := div_pos hD hq
  have aI := div_pos s2 qi
  have posR : 0<(D*(D/q)^(-(2/3):ℝ))/(s^2*(s^2/qInf)^(-(2/3):ℝ)) :=
    div_pos (mul_pos hD (Real.rpow_pos_of_pos aD _)) (mul_pos s2 (Real.rpow_pos_of_pos aI _))
  change Real.exp ((Real.log (D/s^2)+2*Real.log (c30rAFSharpQ v/(2*s)))/3)=_
  rw [rq,←Real.exp_log posR]
  congr 1
  rw [Real.log_div hD.ne' s2.ne',Real.log_div hq.ne' qi.ne',
    Real.log_div (mul_pos hD (Real.rpow_pos_of_pos aD _)).ne' (mul_pos s2 (Real.rpow_pos_of_pos aI _)).ne',
    Real.log_mul hD.ne' (Real.rpow_pos_of_pos aD _).ne',Real.log_mul s2.ne' (Real.rpow_pos_of_pos aI _).ne',
    Real.log_rpow aD,Real.log_rpow aI,Real.log_div hD.ne' hq.ne',Real.log_div s2.ne' qi.ne']
  ring

/-- The four smooth coefficients are the *actual* slots of the rank-one
physical metric, including its mixed term. They are not freely supplied data. -/
theorem c30r_real_normalized_sharp_matrix_slots (s : ℝ) (g : R4) (U : ℂ) (hs : 0<s) :
    let v : C30RAFRankState := (s,(g 0 0+1,U))
    let m := c30rAFNormalizedSharpMatrix s g U
    let A := c30rAFSharpFactors v
    0<c30rAFSharpQ v →
      m 0 0=A 1*g 0 0 ∧
      (∀ i : Ix3,m i.succ 0=A 2*g i.succ 0) ∧
      ∀ i j : Ix3,m i.succ j.succ=A 0*g i.succ j.succ - A 3*(g i.succ 0)*(g j.succ 0) := by
  intro v m A hQ
  let lam := (1-s)/(1+s)
  let Q := c30rAFSharpQ v
  let q := sharpQ lam (-(g 0 0))
  let c := sharpC lam (-(g 0 0))
  let a := c30rAFSharpA v
  have hs1 : 0<1+s := by linarith only [hs]
  have Qi : q=Q/(1+s) := by
    dsimp only [q,Q,c30rAFSharpQ,sharpQ,lam,v]
    field_simp; ring
  have Ci : c=(1-s)*(1+3*s+(1-s)*(g 0 0+1))/(1+s)^2 := by
    dsimp only [c,sharpC,lam]; field_simp; ring
  have qn : q≠0 := by rw [Qi];exact (div_pos hQ hs1).ne'
  have E : q^2-g 0 0*c=1 := by
    simpa only [neg_mul,←sub_eq_add_neg] using sharpQc_identity lam (-(g 0 0))
  have col (i : Ix4) : (g *ᵥ c30rAFTimeAxis) i=g i 0 := by
    simp [Matrix.mulVec,dotProduct,c30rAFTimeAxis,Fin.sum_univ_succ]
  have norm : sharpNorm g c30rAFTimeAxis= -(g 0 0) := by
    simp [sharpNorm,dotProduct,col,c30rAFTimeAxis,Fin.sum_univ_succ]
  have slot (i j : Ix4) : horizontalSharpMetric g c30rAFTimeAxis lam a i j =
      a*(g i j-c/q^2*(g i 0*g j 0)) := by
    simp only [horizontalSharpMetric,horizontalSharpBase,norm,Matrix.smul_apply,smul_eq_mul,
      Matrix.sub_apply,rankTerm_slot,col,c,q]
  have time (i : Ix4) : horizontalSharpMetric g c30rAFTimeAxis lam a i 0=a*g i 0/q^2 := by
    rw [slot]
    calc
      _ = a*g i 0*(q^2-g 0 0*c)/q^2 := by field_simp [qn] <;> ring
      _ = _ := by rw [E,mul_one]
  have F0 : A 0=a := rfl
  have F1 : A 1=a*(2*s/Q)^2 := rfl
  have F2 : A 2=a*(2*s)*(1+s)/Q^2 := rfl
  have F3 : A 3=a*(1-s)*(1+3*s+(1-s)*(g 0 0+1))/Q^2 := rfl
  have t0 : c30rAFSharpUnit s 0=2*s/(1+s) := by simp [c30rAFSharpUnit]
  have tr (i : Ix3) : c30rAFSharpUnit s i.succ=1 := by simp [c30rAFSharpUnit]
  have rd (i j : Ix4) : m i j=c30rAFSharpUnit s i*c30rAFSharpUnit s j*
      horizontalSharpMetric g c30rAFTimeAxis lam a i j := rfl
  refine ⟨?_,?_,?_⟩
  · rw [rd,t0,time,F1,Qi];field_simp [hs1.ne',hQ.ne'] <;> ring
  · intro i; rw [rd,tr,t0,time,F2,Qi];field_simp [hs1.ne',hQ.ne'] <;> ring
  · intro i j;rw [rd,tr,tr,slot,F0,F3,Qi,Ci];field_simp [hs1.ne',hQ.ne'] <;> ring

theorem c30r_real_normalized_sharp_matrix_is_symmetric
    (s : ℝ) (g : R4) (U : ℂ) (sym : g.transpose=g) :
    (c30rAFNormalizedSharpMatrix s g U).transpose=c30rAFNormalizedSharpMatrix s g U := by
  ext i j
  have a := congrArg (fun A : R4=>A i j) sym
  change g j i=g i j at a
  change c30rAFNormalizedSharpMatrix s g U j i=c30rAFNormalizedSharpMatrix s g U i j
  simp only [c30rAFNormalizedSharpMatrix,horizontalSharpMetric,
    horizontalSharpBase,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,rankTerm_slot,a]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_AF_sharp_density_is_original_relative_factor
#print axioms EMClassification.Tod4.c30r_real_normalized_sharp_matrix_slots
