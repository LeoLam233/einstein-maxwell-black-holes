import TOD4_REAL_GRAPH_CONORMAL
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import DOC_ACTUAL_END_METRIC_READ_R3

/-! C30R Appendix Hessian estimate: the genuine first and second
derivatives of the actual Newton potential `-1/(4π |x|)` away
from the singularity. The exact off-centre trace is zero. Later
distributional work supplies the nonzero Dirac part at the pole. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology BigOperators
noncomputable section

def graphNewtonQ (x : SpaceModel) : ℝ := ∑ i : Ix3,(x i)^2
def graphNewtonScale : ℝ := 1/(4*Real.pi)
def graphNewtonPotential (x : SpaceModel) : ℝ := -graphNewtonScale*(graphNewtonQ x)^(-(1/2):ℝ)
def graphNewtonGradient (x : SpaceModel) (i : Ix3) : ℝ :=
  graphNewtonScale*(graphNewtonQ x)^(-(3/2):ℝ)*x i
def graphNewtonHessian (x : SpaceModel) (i j : Ix3) : ℝ :=
  graphNewtonScale*((graphNewtonQ x)^(-(3/2):ℝ)*(if i=j then 1 else 0) -
    3*(graphNewtonQ x)^(-(5/2):ℝ)*x i*x j)

theorem graphNewtonQ_norm (x : SpaceModel) : graphNewtonQ x=‖x‖^2 :=
  (EuclideanSpace.real_norm_sq_eq x).symm

theorem actualGraphNewtonQ_first (x u : SpaceModel) :
    fderiv ℝ graphNewtonQ x u=2*∑ i : Ix3,x i*u i := by
  let L (i : Ix3) : SpaceModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix3 => ℝ) i
  have hD (i : Ix3) : DifferentiableAt ℝ (fun y : SpaceModel => (y i)^2) x :=
    (L i).differentiableAt.pow 2
  unfold graphNewtonQ
  rw [fderiv_fun_sum (fun i _ => hD i),_root_.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (fun y : SpaceModel => ((L i) y)^2) x u = 2*((L i x)*(L i u))
  have hL : HasFDerivAt (L i : SpaceModel→ℝ) (L i) x := (L i).hasFDerivAt
  have h := congrArg (fun A : SpaceModel →L[ℝ] ℝ => A u) (hL.mul hL).fderiv
  have he : (fun y : SpaceModel => ((L i) y)^2) = (L i : SpaceModel→ℝ)*(L i : SpaceModel→ℝ) :=
    funext fun y => pow_two (L i y)
  rw [he,h]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem actualGraphNewtonQ_rpow (x _u : SpaceModel) (p : ℝ) (hx : x≠0) :
    HasFDerivAt (fun y => (graphNewtonQ y)^p)
      ((p*(graphNewtonQ x)^(p-1)) • fderiv ℝ graphNewtonQ x) x := by
  have hq : 0<graphNewtonQ x := by
    rw [graphNewtonQ_norm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hD : DifferentiableAt ℝ graphNewtonQ x := by
    unfold graphNewtonQ
    apply DifferentiableAt.fun_sum
    intro i _
    exact (PiLp.proj 2 (fun _ : Ix3 => ℝ) i).differentiableAt.pow 2
  have h := (Real.hasDerivAt_rpow_const (p:=p) (x:=graphNewtonQ x) (Or.inl hq.ne')).comp_hasFDerivAt x hD.hasFDerivAt
  exact h

theorem actualGraphNewtonPotential_first (x : SpaceModel) (i : Ix3) (hx : x≠0) :
    fderiv ℝ graphNewtonPotential x (endUnitAxis i)=graphNewtonGradient x i := by
  have h := congrArg (fun A : SpaceModel →L[ℝ] ℝ => A (endUnitAxis i))
    ((actualGraphNewtonQ_rpow x (endUnitAxis i) (-(1/2):ℝ) hx).const_mul (-graphNewtonScale)).fderiv
  have hAxis : (∑ j : Ix3,x j*endUnitAxis i j)=x i := by
    have eq (j : Ix3) : endUnitAxis i j=(if i=j then 1 else 0) := rfl
    simp [eq,mul_ite]
  change fderiv ℝ graphNewtonPotential x (endUnitAxis i)=_ at h
  rw [h]
  simp only [smul_apply,smul_eq_mul,actualGraphNewtonQ_first,hAxis,graphNewtonGradient]
  rw [show (-(1/2):ℝ)-1= -(3/2) by norm_num]
  ring

theorem actualGraphNewtonGradient_second (x : SpaceModel) (i j : Ix3) (hx : x≠0) :
    fderiv ℝ (fun y => graphNewtonGradient y i) x (endUnitAxis j) = graphNewtonHessian x i j := by
  let L : SpaceModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix3 => ℝ) i
  have h := congrArg (fun A : SpaceModel →L[ℝ] ℝ => A (endUnitAxis j))
    (((actualGraphNewtonQ_rpow x (endUnitAxis j) (-(3/2):ℝ) hx).const_mul graphNewtonScale).mul
      L.hasFDerivAt).fderiv
  have hAxis : (∑ k : Ix3,x k*endUnitAxis j k)=x j := by
    have eq (k : Ix3) : endUnitAxis j k=(if j=k then 1 else 0) := rfl
    simp [eq,mul_ite]
  have hEntry : L (endUnitAxis j)=(if i=j then 1 else 0) := by
    change (if j=i then (1:ℝ) else 0)=(if i=j then 1 else 0)
    by_cases key : i=j
    · simp [key]
    · simp [key,Ne.symm key]
  change fderiv ℝ (fun y => graphNewtonGradient y i) x (endUnitAxis j)=_ at h
  rw [h]
  simp only [add_apply,smul_apply,smul_eq_mul,actualGraphNewtonQ_first,hAxis,hEntry,graphNewtonHessian]
  have hh : (-(3/2):ℝ)-1= -(5/2) := by norm_num
  rw [hh]
  change _ = graphNewtonScale*((graphNewtonQ x)^(-(3/2):ℝ)*(if i=j then 1 else 0) -
    3*(graphNewtonQ x)^(-(5/2):ℝ)*x i*x j)
  have hLx : L x=x i := rfl
  rw [hLx]
  ring

theorem graphNewtonHessian_trace_off_center (x : SpaceModel) (hx : x≠0) :
    (∑ i : Ix3, graphNewtonHessian x i i)=0 := by
  have qp : 0<graphNewtonQ x := by
    rw [graphNewtonQ_norm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hpow : (graphNewtonQ x)^(-(3/2):ℝ) = graphNewtonQ x*(graphNewtonQ x)^(-(5/2):ℝ) := by
    calc
      _ = (graphNewtonQ x)^((1:ℝ)+(-(5/2):ℝ)) := by norm_num
      _ = (graphNewtonQ x)^(1:ℝ)*(graphNewtonQ x)^(-(5/2):ℝ) := Real.rpow_add qp 1 _
      _ = _ := by rw [Real.rpow_one]
  unfold graphNewtonHessian
  simp only [ite_true,mul_one,←Finset.mul_sum,Finset.sum_sub_distrib]
  have hS : (∑ i : Ix3,3*(graphNewtonQ x)^(-(5/2):ℝ)*x i*x i) =
        (3*(graphNewtonQ x)^(-(5/2):ℝ))*graphNewtonQ x := by
    unfold graphNewtonQ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hS]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [hpow]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphNewtonQ_first
#print axioms EMClassification.Tod4.actualGraphNewtonQ_rpow
#print axioms EMClassification.Tod4.actualGraphNewtonPotential_first
#print axioms EMClassification.Tod4.actualGraphNewtonGradient_second
#print axioms EMClassification.Tod4.graphNewtonHessian_trace_off_center