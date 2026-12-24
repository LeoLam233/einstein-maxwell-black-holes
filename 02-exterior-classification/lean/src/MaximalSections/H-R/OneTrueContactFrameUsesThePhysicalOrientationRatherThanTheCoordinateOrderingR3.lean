
import C30RSeatHorizontalTrueOrthonormal
import C30RSeatHorizontalMaxwellEnergy

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false

/-- A change of physical chart can reverse the spatial coordinate
ordering. Correct only the first screen vector, so the normal and
Killing time are not reflected. This is an actual change of the
basis of the same h, not a change of its orientation data. -/
def c30rTod5ScreenCorrection (ε : ℝ) (J : Matrix Ix4 Ix4 ℝ) : Ix3→ℝ :=
  fun k=>if k=0 then (if 0<ε*J.det then 1 else -1) else 1

theorem c30rTod5_same_normal_and_three_screen_legs_can_be_oriented_by_one_physical_chart_sign
    (A : Cov2) (z n : SpaceTimeModel) (E : Ix3→SpaceTimeModel)
    (h C : Matrix Ix3 Ix3 ℝ) (ε : ℝ) (eps : ε=1 ∨ ε= -1)
    (Cin : IsUnit C.det) (gram : C.transpose*h*C=1)
    (ortho : ∀ i j, chartB A z
      (Fin.cases n (fun k=>∑ a,C a k • E a) i)
      (Fin.cases n (fun k=>∑ a,C a k • E a) j)=normDFrame i j) :
    let T₀ : Ix4→SpaceTimeModel := Fin.cases n (fun i=>∑ a,C a i • E a)
    let J₀ := (normFrameRows T₀).transpose
    let q := c30rTod5ScreenCorrection ε J₀
    let C' := C*Matrix.diagonal q
    let T : Ix4→SpaceTimeModel := Fin.cases n (fun i=>∑ a,C' a i • E a)
    let J := (normFrameRows T).transpose
    IsUnit C'.det ∧ C'.transpose*h*C'=1 ∧
    T 0=n ∧ (∀ i j,chartB A z (T i) (T j)=normDFrame i j) ∧ 0<ε*J.det ∧
    c30rOrientationOfFrame J=ε := by
  intro T₀ J₀ q C' T J
  let b : ℝ := if 0<ε*J₀.det then 1 else -1
  let r : Ix4→ℝ := Fin.cases 1 q
  let L := Matrix.diagonal q
  let R := Matrix.diagonal r
  have qq (i : Ix3) : q i*q i=1 := by
    by_cases e : i=0
    · by_cases s : 0<ε*J₀.det <;> simp [q,c30rTod5ScreenCorrection,e,s]
    · simp [q,c30rTod5ScreenCorrection,e]
  have rr (i : Ix4) : r i*r i=1 :=
    Fin.cases (show r 0*r 0=1 from (one_mul (1:ℝ))) (fun k=>qq k) i
  have cross (i j : Ix3) : C' i j=C i j*q j := by
    change (C*Matrix.diagonal q) i j=_
    rw [Matrix.mul_diagonal]
  have Tv (j : Ix4) : T j=r j • T₀ j := by
    refine Fin.cases ?_ (fun i=>?_) j
    · change n=1 • n
      rw [one_smul]
    · change (∑ a,C' a i • E a)=q i • ∑ a,C a i • E a
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [cross,smul_smul,mul_comm (q i) (C a i)]
  have eqJ : J=J₀*R := by
    ext i j
    change (T j) i=(J₀*Matrix.diagonal r) i j
    rw [Tv j,PiLp.smul_apply,smul_eq_mul,Matrix.mul_diagonal]
    change r j * T₀ j i = T₀ j i*r j
    exact mul_comm _ _
  have Lorth : L.transpose*L=1 := by
    ext i j
    change ((Matrix.diagonal q).transpose*Matrix.diagonal q) i j=
      (1:Matrix Ix3 Ix3 ℝ) i j
    rw [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.diagonal_apply,Matrix.one_apply]
    by_cases e : i=j
    · subst j
      simp only [ite_true,qq]
    · rw [if_neg (Ne.symm e),if_neg e,zero_mul]
  have Dorth : C'.transpose*h*C'=1 := by
    change (C*L).transpose*h*(C*L)=_
    calc
      _ = L.transpose*(C.transpose*h*C)*L := by
        simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [gram,Matrix.mul_one,Lorth]
  have ort (i j : Ix4) : chartB A z (T i) (T j)=normDFrame i j := by
    rw [Tv i,Tv j]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have read : chartB A z (T₀ i) (T₀ j)=normDFrame i j := ortho i j
    rw [read]
    by_cases e : i=j
    · subst j
      rw [←mul_assoc,rr,one_mul]
    · have off : normDFrame i j=0 := by
        rw [normDFrame,Matrix.diagonal_apply,if_neg e]
      rw [off,mul_zero,mul_zero]
  have zeroJ : J₀.det≠0 := by
    have f := congrArg Matrix.det (norm_frame_gram_from_actual_ortho A z T₀ ortho)
    change (J₀.transpose*A z*J₀).det=normDFrame.det at f
    intro zero
    rw [Matrix.det_mul,zero,mul_zero] at f
    have u := congrArg Matrix.det normDFrame_involution
    rw [Matrix.det_mul,Matrix.det_one,←f,zero_mul] at u
    exact zero_ne_one u
  have q0 : q 0=b := by
    simp only [q,c30rTod5ScreenCorrection,ite_true,b]
  have qs (i : Fin 2) : q i.succ=1 := by
    simp only [q,c30rTod5ScreenCorrection,Fin.succ_ne_zero,ite_false]
  have detq : (∏ i : Ix3,q i)=b := by
    rw [Fin.prod_univ_succ,q0]
    simp only [qs,Finset.prod_const_one,mul_one]
  have detL : L.det=b := by
    change (Matrix.diagonal q).det=b
    rw [Matrix.det_diagonal,detq]
  have detR : R.det=b := by
    change (Matrix.diagonal r).det=b
    rw [Matrix.det_diagonal,Fin.prod_univ_succ]
    change 1*(∏ i : Ix3,q i)=b
    rw [detq,one_mul]
  have bz : b≠0 := by unfold b; split <;> norm_num
  have aep : 0<ε*J.det := by
    rw [eqJ,Matrix.det_mul,detR,←mul_assoc]
    have en : ε≠0 := by rcases eps with h|h <;> rw [h] <;> norm_num
    by_cases q : 0<ε*J₀.det
    · change 0<(ε*J₀.det)*(if 0<ε*J₀.det then 1 else -1)
      simpa only [q,if_true,mul_one] using q
    · change 0<(ε*J₀.det)*(if 0<ε*J₀.det then 1 else -1)
      rw [if_neg q,mul_neg_one,neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt q) (mul_ne_zero en zeroJ)
  have sign : c30rOrientationOfFrame J=ε := by
    rcases eps with ep|ep
    · rw [ep,one_mul] at aep
      unfold c30rOrientationOfFrame
      rw [if_pos aep,ep]
    · rw [ep,neg_one_mul,neg_pos] at aep
      unfold c30rOrientationOfFrame
      rw [if_neg (not_lt_of_ge aep.le),ep]
  have U : IsUnit C'.det := by
    change IsUnit (C*L).det
    rw [Matrix.det_mul,detL]
    exact Cin.mul (isUnit_iff_ne_zero.mpr bz)
  exact ⟨U,Dorth,rfl,ort,aep,sign⟩

#print axioms c30rTod5_same_normal_and_three_screen_legs_can_be_oriented_by_one_physical_chart_sign
end
end EMClassification.Tod4
