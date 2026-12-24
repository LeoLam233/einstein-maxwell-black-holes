import integration_tod3.SpinActualNativeCayleyReadsFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth local Spin(3) lift on the actual frame-overlap chart.
The inverse is Cramer's inverse of the true matrix, not an
assumed smooth local section of an abstract covering. -/
namespace EMClassification.Tod3.SpinClifford
open PairedGeometry Filter
open scoped Topology ContDiff BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_spin_real_matrix_det_smooth
    (R : E→SpinRealMatrix) (x : E)
    (D : ∀ i j,ContDiffAt ℝ ∞ (fun y=>R y i j) x) :
    ContDiffAt ℝ ∞ (fun y=>(R y).det) x := by
  have e : (fun y=>(R y).det)=(fun y=>
    R y 0 0*R y 1 1*R y 2 2-R y 0 0*R y 1 2*R y 2 1
    -R y 0 1*R y 1 0*R y 2 2+R y 0 1*R y 1 2*R y 2 0
    +R y 0 2*R y 1 0*R y 2 1-R y 0 2*R y 1 1*R y 2 0) := by
    funext y
    exact Matrix.det_fin_three _
  rw [e]
  exact ((((((D 0 0).mul (D 1 1)).mul (D 2 2)).sub
    (((D 0 0).mul (D 1 2)).mul (D 2 1))).sub
    (((D 0 1).mul (D 1 0)).mul (D 2 2))).add
    (((D 0 1).mul (D 1 2)).mul (D 2 0))).add
    (((D 0 2).mul (D 1 0)).mul (D 2 1)) |>.sub
    (((D 0 2).mul (D 1 1)).mul (D 2 0))

theorem actual_spin_real_matrix_inverse_smooth
    (R : E→SpinRealMatrix) (x : E)
    (D : ∀ i j,ContDiffAt ℝ ∞ (fun y=>R y i j) x)
    (U : IsUnit (R x).det) (i j : Ix3) :
    ContDiffAt ℝ ∞ (fun y=>(R y)⁻¹ i j) x := by
  let T : E→SpinRealMatrix := fun y=>(R y).updateRow j (Pi.single i 1)
  have td (a b : Ix3) : ContDiffAt ℝ ∞ (fun y=>T y a b) x := by
    by_cases h : a=j
    · simp only [T,Matrix.updateRow_apply,h,ite_true]
      exact contDiffAt_const
    · simpa only [T,Matrix.updateRow_apply,h,ite_false] using D a b
  have eq : (fun y=>(R y)⁻¹ i j)=(fun y=>(R y).det⁻¹*(T y).det) := by
    funext y
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    change (R y).det⁻¹*(R y).adjugate i j=_
    rw [Matrix.adjugate_apply]
  rw [eq]
  exact ((actual_spin_real_matrix_det_smooth R x D).inv U.ne_zero).mul
    (actual_spin_real_matrix_det_smooth T x td)

theorem actual_spin_real_matrix_product_smooth
    (A B : E→SpinRealMatrix) (x : E)
    (DA : ∀ i j,ContDiffAt ℝ ∞ (fun y=>A y i j) x)
    (DB : ∀ i j,ContDiffAt ℝ ∞ (fun y=>B y i j) x) (i j : Ix3) :
    ContDiffAt ℝ ∞ (fun y=>(A y*B y) i j) x := by
  have E : (fun y=>(A y*B y) i j)=(fun y=>
    A y i 0*B y 0 j+A y i 1*B y 1 j+A y i 2*B y 2 j) := by
    funext y
    have one : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
    have two : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,one,two]
    ring
  rw [E]
  exact (((DA i 0).mul (DB 0 j)).add ((DA i 1).mul (DB 1 j))).add ((DA i 2).mul (DB 2 j))

theorem actual_spin_Cayley_read_smooth
    (R : E→SpinRealMatrix) (x : E)
    (D : ∀ i j,ContDiffAt ℝ ∞ (fun y=>R y i j) x)
    (U : IsUnit (R x+1).det) (i j : Ix3) :
    ContDiffAt ℝ ∞ (fun y=>actualSpinCayleyReadMatrix (R y) i j) x := by
  have DM (a b : Ix3) : ContDiffAt ℝ ∞ (fun y=>(R y-1) a b) x := by
    change ContDiffAt ℝ ∞ (fun y=>R y a b-(1:SpinRealMatrix) a b) x
    exact (D a b).sub contDiffAt_const
  have DP (a b : Ix3) : ContDiffAt ℝ ∞ (fun y=>(R y+1) a b) x := by
    change ContDiffAt ℝ ∞ (fun y=>R y a b+(1:SpinRealMatrix) a b) x
    exact (D a b).add contDiffAt_const
  exact actual_spin_real_matrix_product_smooth _ _ x DM
    (fun a b=>actual_spin_real_matrix_inverse_smooth (fun y=>R y+1) x DP U a b) i j

theorem actual_spin_Cayley_family_lift_smooth
    (R : E→SpinRealMatrix) (x : E)
    (D : ∀ i j,ContDiffAt ℝ ∞ (fun y=>R y i j) x)
    (U : IsUnit (R x+1).det) :
    let q := fun y=>actualSpinCayleyLift (actualSpinCayleyReadAxis (R y))
    ContDiffAt ℝ ∞ (fun y=>(q y).1) x ∧
      (∀ i,ContDiffAt ℝ ∞ (fun y=>(q y).2 i) x) := by
  let v := fun y=>actualSpinCayleyReadAxis (R y)
  have V (i : Ix3) : ContDiffAt ℝ ∞ (fun y=>v y i) x := by
    fin_cases i
    · exact actual_spin_Cayley_read_smooth R x D U 2 1
    · exact actual_spin_Cayley_read_smooth R x D U 0 2
    · exact actual_spin_Cayley_read_smooth R x D U 1 0
  have A : ContDiffAt ℝ ∞ (fun y=>1+dot (v y) (v y)) x := by
    change ContDiffAt ℝ ∞ (fun y=>1+(v y 0*v y 0+v y 1*v y 1+v y 2*v y 2)) x
    exact contDiffAt_const.add ((((V 0).mul (V 0)).add ((V 1).mul (V 1))).add ((V 2).mul (V 2)))
  have pos : 0<1+dot (v x) (v x) := by
    unfold dot
    nlinarith only [sq_nonneg (v x 0),sq_nonneg (v x 1),sq_nonneg (v x 2)]
  have sq := A.sqrt pos.ne'
  have S : ContDiffAt ℝ ∞ (fun y=>(actualSpinCayleyRadius (v y))⁻¹) x :=
    sq.inv (actual_spin_Cayley_radius_sq (v x)).1.ne'
  refine ⟨S,?_⟩
  intro i
  change ContDiffAt ℝ ∞ (fun y=>-((actualSpinCayleyRadius (v y))⁻¹)*v y i) x
  exact S.neg.mul (V i)

theorem actual_spin_smooth_lift_on_same_overlap
    (R : E→SpinRealMatrix) (x : E)
    (D : ∀ i j,ContDiffAt ℝ ∞ (fun y=>R y i j) x)
    (O : ∀ᶠ y in 𝓝 x,(R y).transpose*R y=1)
    (U : IsUnit (R x+1).det) :
    ∃ q : E→NativeSpinQuaternion,ContDiffAt ℝ ∞ (fun y=>(q y).1) x ∧
      (∀ i,ContDiffAt ℝ ∞ (fun y=>(q y).2 i) x) ∧
      ∀ᶠ y in 𝓝 x,nativeSpinQNorm (q y)=1 ∧ nativeSpinQMatrix (q y)=R y := by
  have ds : ContDiffAt ℝ ∞ (fun y=>(R y+1).det) x := by
    apply actual_spin_real_matrix_det_smooth (fun y=>R y+1) x
    intro i j
    change ContDiffAt ℝ ∞ (fun y=>R y i j+(1:SpinRealMatrix) i j) x
    exact (D i j).add contDiffAt_const
  have P : ∀ᶠ y in 𝓝 x,(R y+1).det≠0 :=
    ds.continuousAt.tendsto.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds (show (R x+1).det∉{0} from U.ne_zero))
  let q := fun y=>actualSpinCayleyLift (actualSpinCayleyReadAxis (R y))
  have J := actual_spin_Cayley_family_lift_smooth R x D U
  refine ⟨q,J.1,J.2,?_⟩
  filter_upwards [O,P] with y yo yp
  exact actual_spin_Cayley_read_true_physical_overlap (R y) yo (isUnit_iff_ne_zero.mpr yp)

#print axioms actual_spin_real_matrix_inverse_smooth
#print axioms actual_spin_Cayley_family_lift_smooth
#print axioms actual_spin_smooth_lift_on_same_overlap
end
end EMClassification.Tod3.SpinClifford
