import TOD2_REALIZATION_ACTUAL_ANALYTIC_SIGNED_EINSTEIN_MAXWELL_R3
import TOD2_REALIZATION_MP_TRUE_ANALYTIC_SIGNED_FACTOR_R3

/-! True spacetime analytic jets of the signed-collar equations.
Take actual four-dimensional partials before restricting to the
radial continuation line. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceTimeModel

theorem original_actual_partial_analytic
    (f:V→ℝ) (x:V) (i:Ix4) (hf:AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y=>chartPartial f y i) x := by
  let L := ContinuousLinearMap.apply ℝ ℝ (eAxis i)
  have a : AnalyticAt ℝ (fun T:V→L[ℝ]ℝ=>L T) (fderiv ℝ f x) := L.analyticAt _
  have fA : AnalyticAt ℝ (fderiv ℝ f) x := hf.fderiv
  exact a.comp fA

theorem original_actual_finite_sum_analytic {α:Type*} (s:Finset α) (f:α→V→ℝ) (x:V)
    (h:∀a∈s,AnalyticAt ℝ (f a) x) :
    AnalyticAt ℝ (fun y=>∑a∈s,f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (analyticAt_const : AnalyticAt ℝ (fun _ : V=>(0:ℝ)) x)
  | insert a s ha ih =>
    have t := (h a (Finset.mem_insert_self _ _)).add
      (ih (fun b hb=>h b (Finset.mem_insert_of_mem hb)))
    have e : (fun y=>∑b∈insert a s,f b y)=(f a+fun y=>∑b∈s,f b y) := by
      funext y
      rw [Finset.sum_insert ha]
      rfl
    rw [e]
    exact t

theorem original_actual_christoffel_analytic (g:Cov2) (x:V) (a i j:Ix4)
    (G:∀i j,AnalyticAt ℝ (fun y=>g y i j) x)
    (I:∀i j,AnalyticAt ℝ (fun y=>((g y)⁻¹) i j) x) :
    AnalyticAt ℝ (fun y=>christoffel g y a i j) x := by
  unfold christoffel
  refine (original_actual_finite_sum_analytic Finset.univ _ x (fun b _=>?_)).div analyticAt_const (by norm_num)
  exact (I a b).mul
    (((original_actual_partial_analytic _ x i (G b j)).add (original_actual_partial_analytic _ x j (G b i))).sub
      (original_actual_partial_analytic _ x b (G i j)))

theorem original_actual_Ricci_analytic (g:Cov2) (x:V) (i j:Ix4)
    (G:∀i j,AnalyticAt ℝ (fun y=>g y i j) x)
    (I:∀i j,AnalyticAt ℝ (fun y=>((g y)⁻¹) i j) x) :
    AnalyticAt ℝ (fun y=>ricci g y i j) x := by
  let C (a b c:Ix4) := original_actual_christoffel_analytic g x a b c G I
  unfold ricci
  refine original_actual_finite_sum_analytic Finset.univ _ x (fun k _=>?_ )
  refine ((original_actual_partial_analytic _ x k (C k i j)).sub (original_actual_partial_analytic _ x j (C k i k))).add ?_
  exact original_actual_finite_sum_analytic Finset.univ _ x (fun l _=>
    ((C k k l).mul (C l i j)).sub ((C k j l).mul (C l i k)))

theorem original_actual_raised_F_analytic (g F:Cov2) (x:V) (i j:Ix4)
    (I:∀i j,AnalyticAt ℝ (fun y=>((g y)⁻¹) i j) x)
    (A:∀i j,AnalyticAt ℝ (fun y=>F y i j) x) :
    AnalyticAt ℝ (fun y=>raiseTwo g F y i j) x := by
  unfold raiseTwo
  exact original_actual_finite_sum_analytic Finset.univ _ x (fun a _=>
    original_actual_finite_sum_analytic Finset.univ _ x (fun b _=>((I i a).mul (I j b)).mul (A a b)))

theorem original_actual_Faraday_star_analytic (g F:Cov2) (x:V) (i j:Ix4)
    (I:∀i j,AnalyticAt ℝ (fun y=>((g y)⁻¹) i j) x)
    (A:∀i j,AnalyticAt ℝ (fun y=>F y i j) x)
    (detA:AnalyticAt ℝ (fun y=>(g y).det) x) (volume:0< -(g x).det) :
    AnalyticAt ℝ (fun y=>hodgeTwo g F y i j) x := by
  unfold hodgeTwo
  let D := fun y:V=> -(g y).det
  have Da : AnalyticAt ℝ D x := detA.neg
  have volA : AnalyticAt ℝ (Real.sqrt ∘ D) x :=
    (norm_real_analytic_positive_sqrt (D x) volume).comp Da
  have two : AnalyticAt ℝ (fun _ : V=>(2:ℝ)) x := analyticAt_const
  refine (volA.div two (by norm_num)).mul ?_
  exact original_actual_finite_sum_analytic Finset.univ _ x (fun a _=>
    original_actual_finite_sum_analytic Finset.univ _ x (fun b _=>
      analyticAt_const.mul (original_actual_raised_F_analytic g F x a b I A)))

theorem original_actual_Maxwell_stress_analytic (g F:Cov2) (x:V) (i j:Ix4)
    (G:∀i j,AnalyticAt ℝ (fun y=>g y i j) x)
    (I:∀i j,AnalyticAt ℝ (fun y=>((g y)⁻¹) i j) x)
    (A:∀i j,AnalyticAt ℝ (fun y=>F y i j) x) :
    AnalyticAt ℝ (fun y=>emStress g F y i j) x := by
  unfold emStress
  refine (original_actual_finite_sum_analytic Finset.univ _ x (fun a _=>?_)).sub
    (((G i j).div analyticAt_const (by norm_num)).mul (original_actual_finite_sum_analytic Finset.univ _ x (fun a _=>?_)))
  · exact original_actual_finite_sum_analytic Finset.univ _ x (fun b _=>((A i a).mul (I a b)).mul (A j b))
  · exact original_actual_finite_sum_analytic Finset.univ _ x (fun b _=>
      (A a b).mul (original_actual_raised_F_analytic g F x a b I A))

theorem original_actual_alternating_Maxwell_derivative_analytic (F:Cov2) (x:V) (i j k:Ix4)
    (A:∀i j,AnalyticAt ℝ (fun y=>F y i j) x) :
    AnalyticAt ℝ (fun y=>exteriorDerivative F y i j k) x := by
  unfold exteriorDerivative
  exact ((original_actual_partial_analytic _ x i (A j k)).add
    (original_actual_partial_analytic _ x j (A k i))).add (original_actual_partial_analytic _ x k (A i j))

theorem original_analytic_collar_continues_same_physical_EM
    (g F:Cov2) (line:ℝ→V) (ρ:ℝ) (r0:0<ρ)
    (lineA:AnalyticOnNhd ℝ line (Ioo (-ρ) ρ))
    (G:∀r∈Ioo (-ρ) ρ,∀i j,AnalyticAt ℝ (fun y=>g y i j) (line r))
    (I:∀r∈Ioo (-ρ) ρ,∀i j,AnalyticAt ℝ (fun y=>((g y)⁻¹) i j) (line r))
    (A:∀r∈Ioo (-ρ) ρ,∀i j,AnalyticAt ℝ (fun y=>F y i j) (line r))
    (detA:∀r∈Ioo (-ρ) ρ,AnalyticAt ℝ (fun y=>(g y).det) (line r) ∧ 0< -(g (line r)).det)
    (physical:∀r∈Ioo (0:ℝ) ρ,EinsteinMaxwellAt g F (line r)) :
    ∀r∈Ioo (-ρ) ρ,EinsteinMaxwellAt g F (line r) := by
  apply original_signed_analytic_full_physical_equations_continue g F line ρ r0 _ _ _ physical
  · intro i j r hr
    exact (((original_actual_Ricci_analytic g (line r) i j (G r hr) (I r hr)).sub
      (analyticAt_const.mul (original_actual_Maxwell_stress_analytic g F (line r) i j (G r hr) (I r hr) (A r hr)))).comp
      (lineA r hr))
  · intro i j k r hr
    exact (original_actual_alternating_Maxwell_derivative_analytic F (line r) i j k (A r hr)).comp (lineA r hr)
  · intro i j k r hr
    have h a b := original_actual_Faraday_star_analytic g F (line r) a b (I r hr) (A r hr)
      (detA r hr).1 (detA r hr).2
    exact (original_actual_alternating_Maxwell_derivative_analytic (hodgeTwo g F) (line r) i j k h).comp (lineA r hr)

end
end EMClassification
#print axioms EMClassification.original_actual_partial_analytic
#print axioms EMClassification.original_actual_Ricci_analytic
#print axioms EMClassification.original_actual_Faraday_star_analytic
#print axioms EMClassification.original_analytic_collar_continues_same_physical_EM
