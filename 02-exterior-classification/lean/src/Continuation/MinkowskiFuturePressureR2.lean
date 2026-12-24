import C30RLead14FutureClockOrientationR3

namespace EMClassification.Tod4
open Set Function
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_minkowski_four_entry_row (a b : SpaceTimeModel) :
    graphMinkowskiPair a b= -(a 0*b 0)+(a 1*b 1+a 2*b 2+a 3*b 3) := by
  unfold graphMinkowskiPair
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  have i : Fin.succ (0:Fin 3)=(1:Fin 4) := rfl
  have j : (Fin.succ (0:Fin 2)).succ=(2:Fin 4) := rfl
  have k : (Fin.succ (0:Fin 1)).succ.succ=(3:Fin 4) := rfl
  rw [i,j,k]
  ring

/-- The two future-directed Lorentz covectors keep the exact
positive pressure margin in their mixed pairing. This does not
require the stationary vertical to be timelike. -/
theorem c30rLead14_future_same_sheet_keeps_the_pressure_in_the_mixed_pair
    (u v : SpaceTimeModel) (d : ℝ) (d₀ : 0≤d)
    (U : 0≤u 0) (V : 0≤v 0)
    (A : d≤ -graphMinkowskiPair u u) (B : d≤ -graphMinkowskiPair v v) :
    d≤ -graphMinkowskiPair u v := by
  let a := (u 1)^2+(u 2)^2+(u 3)^2
  let b := (v 1)^2+(v 2)^2+(v 3)^2
  let e := u 1*v 1+u 2*v 2+u 3*v 3
  rw [c30rLead14_minkowski_four_entry_row] at A B ⊢
  have a₀ : 0≤a := by dsimp only [a]; positivity
  have b₀ : 0≤b := by dsimp only [b]; positivity
  have aa : a≤(u 0)^2-d := by dsimp only [a]; nlinarith only [A]
  have bb : b≤(v 0)^2-d := by dsimp only [b]; nlinarith only [B]
  have us : Real.sqrt d≤u 0 := (Real.sqrt_le_iff).mpr ⟨U,by linarith only [aa,a₀]⟩
  have vs : Real.sqrt d≤v 0 := (Real.sqrt_le_iff).mpr ⟨V,by linarith only [bb,b₀]⟩
  have dd : d≤u 0*v 0 := by
    have z := mul_le_mul us vs (Real.sqrt_nonneg d) U
    simpa only [Real.mul_self_sqrt d₀] using z
  have C : e^2≤a*b := by
    dsimp only [e,a,b]
    nlinarith only [sq_nonneg (u 1*v 2-u 2*v 1),sq_nonneg (u 1*v 3-u 3*v 1),
      sq_nonneg (u 2*v 3-u 3*v 2)]
  have D : e^2≤(u 0*v 0-d)^2 := by
    calc
      e^2 ≤ a*b := C
      _ ≤ ((u 0)^2-d)*((v 0)^2-d) :=
        mul_le_mul aa bb b₀ (a₀.trans aa)
      _ ≤ (u 0*v 0-d)^2 := by
        have z := mul_nonneg d₀ (sq_nonneg (u 0-v 0))
        nlinarith only [z]
  have E : e≤u 0*v 0-d := by
    by_contra! z
    have l : 0<e-(u 0*v 0-d) := sub_pos.mpr z
    have r : 0<e+(u 0*v 0-d) := by linarith only [dd,z]
    have T := mul_pos l r
    nlinarith only [T,D]
  change d≤ -(-(u 0*v 0)+e)
  linarith only [E]

theorem c30rLead14_real_future_pressure_sheet_is_closed_convex (d : ℝ) (d₀ : 0≤d) :
    IsClosed {v : SpaceTimeModel | 0≤v 0 ∧ d≤ -graphMinkowskiPair v v} ∧
    Convex ℝ {v : SpaceTimeModel | 0≤v 0 ∧ d≤ -graphMinkowskiPair v v} := by
  let e (i : Ix4) : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) i
  have C (i : Ix4) : Continuous (e i) := (e i).continuous
  have F : Continuous (fun v : SpaceTimeModel=> -graphMinkowskiPair v v) := by
    simp_rw [c30rLead14_minkowski_four_entry_row]
    exact ((((C 0).mul (C 0)).neg.add
      ((((C 1).mul (C 1)).add ((C 2).mul (C 2))).add ((C 3).mul (C 3)))).neg)
  refine ⟨(isClosed_le continuous_const (C 0)).inter (isClosed_le continuous_const F),?_⟩
  intro u U v V a b a₀ b₀ ab
  have u0 : 0≤u 0 := U.1
  have v0 : 0≤v 0 := V.1
  have uu : d≤ -graphMinkowskiPair u u := U.2
  have vv : d≤ -graphMinkowskiPair v v := V.2
  have uv := c30rLead14_future_same_sheet_keeps_the_pressure_in_the_mixed_pair u v d d₀ u0 v0 uu vv
  have h : a^2+2*a*b+b^2=1 := by nlinarith only [congrArg (fun x : ℝ=>x^2) ab]
  refine ⟨?_,?_⟩
  · change 0≤(a • u+b • v) 0
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    positivity
  · change d≤ -graphMinkowskiPair (a • u+b • v) (a • u+b • v)
    calc
      d = (a^2+2*a*b+b^2)*d := by rw [h,one_mul]
      _ ≤ a^2*(-graphMinkowskiPair u u)+(2*a*b)*(-graphMinkowskiPair u v)+
          b^2*(-graphMinkowskiPair v v) := by
        rw [add_mul,add_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left uu (sq_nonneg a))
          (mul_le_mul_of_nonneg_left uv (by positivity))) (mul_le_mul_of_nonneg_left vv (sq_nonneg b))
      _ = -graphMinkowskiPair (a • u+b • v) (a • u+b • v) := by
        simp only [c30rLead14_minkowski_four_entry_row,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
        ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_real_future_pressure_sheet_is_closed_convex
