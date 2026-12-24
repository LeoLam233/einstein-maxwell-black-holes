
import C30RSeatHorizontalMaxwellEnergy
import C30RSeatHorizontalFrameShift

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.PairedGeometry
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_det_from_one_axial_row
    (B : Matrix Ix4 Ix4 ℝ) (t : ℝ) (b₀ : B 0 0=t) (row : ∀ i : Ix3,B 0 i.succ=0) :
    B.det=t*(B.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,b₀,row,Fin.succAbove_zero,
    mul_zero,zero_mul,Finset.sum_const_zero,add_zero]

/-- The sign of a normalized screen basis is exactly the sign of the
physical Lorentz tetrad in the native product. Its determinant is
not an independent orientation premise: replacing the future normal
column by the actual original clock costs exactly its measured lapse.
The positive time and lapse factors cancel from the sign. -/
theorem c30rTod5_real_future_clock_and_lapse_pay_the_signed_native_screen_determinant
    (n : SpaceTimeModel) (E : Ix3→SpaceTimeModel) (C : Matrix Ix3 Ix3 ℝ)
    (a N : ℝ) (X : V3)
    (axes : ∀ i j,(E j) i.succ=C i j)
    (split : a • eAxis 0=N • n+∑ i,X i • E i) :
    let J := (normFrameRows (Fin.cases n E)).transpose
    N*J.det=a*C.det := by
  intro J
  let T := a • eAxis 0
  let L := (normFrameRows (Fin.cases T E)).transpose
  let P : Matrix Ix4 Ix4 ℝ := Matrix.of (fun i j=>
    Fin.cases (Fin.cases N X i) (fun k : Ix3=>if i=k.succ then 1 else 0) j)
  have p00 : P 0 0=N := rfl
  have p0 (j : Ix3) : P 0 j.succ=0 := by
    change (if (0:Ix4)=j.succ then (1:ℝ) else 0)=0
    exact if_neg (Ne.symm j.succ_ne_zero)
  have pr (i j : Ix3) : P i.succ j.succ=(1:Matrix Ix3 Ix3 ℝ) i j := by
    change (if i.succ=j.succ then (1:ℝ) else 0)=_
    simp only [Fin.succ_inj,Matrix.one_apply]
  have Mo : P.submatrix Fin.succ Fin.succ=1 := by ext i j; exact pr i j
  have dP : P.det=N := by rw [c30rTod5_det_from_one_axial_row P N p00 p0,Mo,Matrix.det_one,mul_one]
  have m0 : (L.transpose) 0 0=a := by
    change (a • eAxis 0) 0=a
    change a*1=a
    exact mul_one a
  have mr (i : Ix3) : (L.transpose) 0 i.succ=0 := by
    change a*(if i.succ=0 then 1 else 0)=0
    rw [if_neg i.succ_ne_zero,mul_zero]
  have ML : (L.transpose).submatrix Fin.succ Fin.succ=C.transpose := by
    ext i j
    exact axes j i
  have dL : L.det=a*C.det := by
    rw [←Matrix.det_transpose L,c30rTod5_det_from_one_axial_row L.transpose a m0 mr,ML,Matrix.det_transpose]
  have eq : J*P=L := by
    ext i j
    refine Fin.cases ?_ (fun k=>?_) j
    · rw [Matrix.mul_apply,Fin.sum_univ_succ]
      change n i*N+(∑ k : Ix3,(E k) i*X k)=T i
      have ev := congrArg (fun u : SpaceTimeModel=>u i) split
      change T i=(N • n+∑ k,X k • E k) i at ev
      rw [ev]
      simp only [_root_.add_apply,_root_.sum_apply,PiLp.smul_apply,smul_eq_mul]
      rw [mul_comm (n i)]
      congr 1
      exact Finset.sum_congr rfl (fun k _=>mul_comm _ _)
    · rw [Matrix.mul_apply]
      change (∑ u : Ix4,J i u*(if u=k.succ then (1:ℝ) else 0))=(E k) i
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] <;> rfl
  have r := congrArg Matrix.det eq
  rw [Matrix.det_mul,dP,dL,mul_comm J.det] at r
  exact r

theorem c30rTod5_the_same_future_normal_frame_sign_is_the_sign_of_its_own_physical_screen_coframe
    (n : SpaceTimeModel) (E : Ix3→SpaceTimeModel) (C : Matrix Ix3 Ix3 ℝ)
    (a N : ℝ) (X : V3) (ε : ℝ)
    (ap : 0<a) (np : 0<N)
    (axes : ∀ i j,(E j) i.succ=C i j)
    (split : a • eAxis 0=N • n+∑ i,X i • E i)
    (positive : 0<ε*(normFrameRows (Fin.cases n E)).transpose.det) :
    0<ε*C.det := by
  have e := c30rTod5_real_future_clock_and_lapse_pay_the_signed_native_screen_determinant
    n E C a N X axes split
  have p₀ := mul_pos np positive
  have eq := congrArg (fun t : ℝ=>ε*t) e
  by_contra! le
  have p₁ := mul_nonpos_of_nonneg_of_nonpos ap.le le
  nlinarith only [eq,p₀,p₁]

#print axioms c30rTod5_real_future_clock_and_lapse_pay_the_signed_native_screen_determinant
end
end EMClassification.Tod4
