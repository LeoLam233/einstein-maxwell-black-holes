import EINSTEIN_MAXWELL
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The original KN exterior and signed collars use the same
physical equations even at spherical axes and null faces.
Here all three actual coordinate residuals are shown continuous
from the actual all-order chart fields and strict Lorentz sign. -/
namespace EMClassification.ConverseGlue
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem converse_actual_full_matrix_det_smooth (g:Cov2) (x:SpaceTimeModel)
    (D:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) x) :
    ContDiffAt ℝ ∞ (fun y=>(g y).det) x := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  refine ContDiffAt.sum (fun p _=>?_ )
  have H (s:Finset Ix4) : ContDiffAt ℝ ∞ (fun y=>∏ i∈s,g y (p i) i) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact contDiffAt_const
    | insert i s hi IH =>
      simp only [Finset.prod_insert hi]
      exact (D (p i) i).mul IH
  exact contDiffAt_const.mul (H Finset.univ)

theorem converse_actual_full_matrix_inverse_smooth (g:Cov2) (x:SpaceTimeModel)
    (D:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) x) (U:IsUnit (g x).det) (i j:Ix4) :
    ContDiffAt ℝ ∞ (fun y=>((g y)⁻¹) i j) x := by
  let T : Cov2 := fun y=>(g y).updateRow j (Pi.single i 1)
  have td (a b:Ix4) : ContDiffAt ℝ ∞ (fun y=>T y a b) x := by
    by_cases h:a=j
    · simp only [T,Matrix.updateRow_apply,h,ite_true]
      exact contDiffAt_const
    · simpa only [T,Matrix.updateRow_apply,h,ite_false] using D a b
  have E : (fun y=>((g y)⁻¹) i j)=(fun y=>(g y).det⁻¹*(T y).det) := by
    funext y
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    change (g y).det⁻¹*(g y).adjugate i j=_
    rw [Matrix.adjugate_apply]
  rw [E]
  exact ((converse_actual_full_matrix_det_smooth g x D).inv U.ne_zero).mul
    (converse_actual_full_matrix_det_smooth T x td)

theorem converse_actual_chart_partial_smooth (u:SpaceTimeModel→ℝ) (x:SpaceTimeModel)
    (D:ContDiffAt ℝ ∞ u x) (i:Ix4) :
    ContDiffAt ℝ ∞ (fun y=>chartPartial u y i) x := by
  have T : ContDiffAt ℝ ∞ (fderiv ℝ u) x := D.fderiv_right (m:=∞) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (eAxis i)).contDiff.contDiffAt.comp x T

theorem converse_actual_Christoffel_smooth (g:Cov2) (x:SpaceTimeModel)
    (D:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) x) (U:IsUnit (g x).det)
    (a i j:Ix4) :
    ContDiffAt ℝ ∞ (fun y=>christoffel g y a i j) x := by
  have Q := converse_actual_full_matrix_inverse_smooth g x D U
  have H (i j k:Ix4) : ContDiffAt ℝ ∞ (fun y=>chartPartial (fun z=>g z i j) y k) x :=
    converse_actual_chart_partial_smooth _ x (D i j) k
  unfold christoffel
  simp only [div_eq_mul_inv]
  exact (ContDiffAt.sum (fun b _=>(Q a b).mul (((H b j i).add (H b i j)).sub (H i j b)))).mul
    contDiffAt_const

theorem converse_actual_Ricci_smooth (g:Cov2) (x:SpaceTimeModel)
    (D:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) x) (U:IsUnit (g x).det)
    (i j:Ix4) :
    ContDiffAt ℝ ∞ (fun y=>ricci g y i j) x := by
  have G := converse_actual_Christoffel_smooth g x D U
  have H (i j k l:Ix4) :
      ContDiffAt ℝ ∞ (fun y=>chartPartial (fun z=>christoffel g z i j k) y l) x :=
    converse_actual_chart_partial_smooth _ x (G i j k) l
  unfold ricci
  refine ContDiffAt.sum (fun k _=> ((H k i j k).sub (H k i k j)).add ?_)
  exact ContDiffAt.sum fun l _=>((G k k l).mul (G l i j)).sub ((G k j l).mul (G l i k))

theorem converse_actual_raised_Faraday_smooth (g F:Cov2) (x:SpaceTimeModel)
    (D:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) x) (U:IsUnit (g x).det)
    (V:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>F y i j) x) (i j:Ix4) :
    ContDiffAt ℝ ∞ (fun y=>raiseTwo g F y i j) x := by
  have Q := converse_actual_full_matrix_inverse_smooth g x D U
  unfold raiseTwo
  exact ContDiffAt.sum fun a _=>ContDiffAt.sum fun b _=>((Q i a).mul (Q j b)).mul (V a b)

theorem converse_actual_emStress_smooth (g F:Cov2) (x:SpaceTimeModel)
    (D:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) x) (U:IsUnit (g x).det)
    (V:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>F y i j) x) (i j:Ix4) :
    ContDiffAt ℝ ∞ (fun y=>emStress g F y i j) x := by
  have Q := converse_actual_full_matrix_inverse_smooth g x D U
  have R := converse_actual_raised_Faraday_smooth g F x D U V
  unfold emStress
  simp only [div_eq_mul_inv]
  refine ContDiffAt.sub (ContDiffAt.sum fun a _=>ContDiffAt.sum fun b _=>
    ((V i a).mul (Q a b)).mul (V j b)) ?_
  exact ((D i j).mul contDiffAt_const).mul
    (ContDiffAt.sum fun a _=>ContDiffAt.sum fun b _=>(V a b).mul (R a b))

theorem converse_actual_hodge_Faraday_smooth (g F:Cov2) (x:SpaceTimeModel)
    (D:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) x) (N:(g x).det<0)
    (V:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>F y i j) x) (i j:Ix4) :
    ContDiffAt ℝ ∞ (fun y=>hodgeTwo g F y i j) x := by
  have U := isUnit_iff_ne_zero.mpr N.ne
  have R := converse_actual_raised_Faraday_smooth g F x D U V
  have H := (converse_actual_full_matrix_det_smooth g x D).neg.sqrt (neg_pos.mpr N).ne'
  unfold hodgeTwo
  simp only [div_eq_mul_inv]
  exact (H.mul contDiffAt_const).mul (ContDiffAt.sum fun a _=>ContDiffAt.sum fun b _=>
    contDiffAt_const.mul (R a b))

theorem converse_actual_exterior_derivative_smooth (F:Cov2) (x:SpaceTimeModel)
    (V:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>F y i j) x) (i j k:Ix4) :
    ContDiffAt ℝ ∞ (fun y=>exteriorDerivative F y i j k) x := by
  unfold exteriorDerivative
  exact ((converse_actual_chart_partial_smooth _ x (V j k) i).add
    (converse_actual_chart_partial_smooth _ x (V k i) j)).add
    (converse_actual_chart_partial_smooth _ x (V i j) k)

theorem converse_actual_electrovac_extends_to_ordinary_chart_limit
    (g F:Cov2) (x:SpaceTimeModel) (D:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>g y i j) x)
    (N:(g x).det<0) (V:∀ i j:Ix4,ContDiffAt ℝ ∞ (fun y=>F y i j) x)
    (z:ℕ→SpaceTimeModel) (L:Tendsto z atTop (𝓝 x))
    (E:∀ k,EinsteinMaxwellAt g F (z k)) :
    EinsteinMaxwellAt g F x := by
  have U := isUnit_iff_ne_zero.mpr N.ne
  have P := converse_actual_Ricci_smooth g x D U
  have S := converse_actual_emStress_smooth g F x D U V
  have H := converse_actual_hodge_Faraday_smooth g F x D N V
  refine ⟨fun i j=>?_,fun i j k=>?_,fun i j k=>?_⟩
  · have A := (P i j).continuousAt.tendsto.comp L
    have B := (contDiffAt_const.mul (S i j) :
      ContDiffAt ℝ ∞ (fun y=>(2:ℝ)*emStress g F y i j) x).continuousAt.tendsto.comp L
    exact tendsto_nhds_unique A (B.congr (fun n=>(E n).1 i j |>.symm))
  · have A := (converse_actual_exterior_derivative_smooth F x V i j k).continuousAt.tendsto.comp L
    exact tendsto_nhds_unique A (tendsto_const_nhds.congr (fun n=>(E n).2.1 i j k |>.symm))
  · have A := (converse_actual_exterior_derivative_smooth (hodgeTwo g F) x H i j k).continuousAt.tendsto.comp L
    exact tendsto_nhds_unique A (tendsto_const_nhds.congr (fun n=>(E n).2.2 i j k |>.symm))

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.converse_actual_Christoffel_smooth
#print axioms EMClassification.ConverseGlue.converse_actual_hodge_Faraday_smooth
#print axioms EMClassification.ConverseGlue.converse_actual_electrovac_extends_to_ordinary_chart_limit
