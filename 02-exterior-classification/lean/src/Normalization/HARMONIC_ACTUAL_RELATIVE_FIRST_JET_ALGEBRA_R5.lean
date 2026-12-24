import TOD2_NORM_HARMONIC_ACTUAL_SAME_END_SCALAR_C1_TRANSPORT_R3
import TOD2_NORM_HARMONIC_ACTUAL_SPATIAL_HESSIAN_FROM_TRUE_AXES
import TOD2_NORM_ACTUAL_ORDINARY_SECOND_PRODUCT_R2

/-! Relative true exterior first jets form an algebra at any fixed
nonnegative rate. In particular exact physical changes of chart can
multiply the same coordinate components without losing derivatives. -/
namespace EMClassification
open Set Filter Function Tod4
open EMClassification.Tod3.RestNewton
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def NormActualRestRelativeFirstJet (f:SpaceModel→ℝ) (a b:ℝ) : Prop :=
  ∃R C:ℝ,1≤R ∧ 0≤C ∧ ∀x:SpaceModel,R<‖x‖→
    DifferentiableAt ℝ f x ∧ |f x-a|≤C*‖x‖^(-b) ∧
    ∀i:Ix3,|graphDir (endUnitAxis i) f x|≤C*‖x‖^(-b-1)

theorem norm_actual_rest_relative_first_jet_const (a b:ℝ) :
    NormActualRestRelativeFirstJet (fun _:SpaceModel=>a) a b := by
  refine ⟨1,0,le_rfl,le_rfl,fun x _=>⟨differentiableAt_const _,?_ ,?_⟩⟩
  · simp
  · intro i
    change |fderiv ℝ (fun _:SpaceModel=>a) x (endUnitAxis i)|≤_
    have H : HasFDerivAt (fun _:SpaceModel=>a) (0:SpaceModel→L[ℝ]ℝ) x := hasFDerivAt_const _ _
    rw [H.fderiv]
    simp

theorem norm_actual_rest_relative_first_jet_add (f g:SpaceModel→ℝ) (a c b:ℝ)
    (F:NormActualRestRelativeFirstJet f a b) (G:NormActualRestRelativeFirstJet g c b) :
    NormActualRestRelativeFirstJet (fun x=>f x+g x) (a+c) b := by
  obtain ⟨R,C,R1,C0,F⟩ := F
  obtain ⟨S,D,_,D0,G⟩ := G
  refine ⟨max R S,C+D,R1.trans (le_max_left _ _),add_nonneg C0 D0,?_⟩
  intro x X
  obtain ⟨C₁,C₂,C₃⟩ := F x ((le_max_left _ _).trans_lt X)
  obtain ⟨D₁,D₂,D₃⟩ := G x ((le_max_right _ _).trans_lt X)
  refine ⟨C₁.add D₁,?_ ,?_⟩
  · rw [show f x+g x-(a+c)=(f x-a)+(g x-c) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add C₂ D₂)
  · intro i
    change |fderiv ℝ (fun y=>f y+g y) x (endUnitAxis i)|≤_
    have GG : HasFDerivAt (fun y:SpaceModel=>f y+g y) (fderiv ℝ f x+fderiv ℝ g x) x := C₁.hasFDerivAt.add D₁.hasFDerivAt
    rw [GG.fderiv,_root_.add_apply,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (C₃ i) (D₃ i))

theorem norm_actual_rest_relative_first_jet_mul (f g:SpaceModel→ℝ) (a c b:ℝ) (b0:0≤b)
    (F:NormActualRestRelativeFirstJet f a b) (G:NormActualRestRelativeFirstJet g c b) :
    NormActualRestRelativeFirstJet (fun x=>f x*g x) (a*c) b := by
  obtain ⟨R,C,R1,C0,F⟩ := F
  obtain ⟨S,D,_,D0,G⟩ := G
  let A:=|a|+C
  let B:=|c|+D
  let K:=|c| *C+A*D+B*C
  have A0 : 0≤A := add_nonneg (abs_nonneg _) C0
  have B0 : 0≤B := add_nonneg (abs_nonneg _) D0
  refine ⟨max R S,K,R1.trans (le_max_left _ _),by positivity,?_⟩
  intro x X
  obtain ⟨C₁,C₂,C₃⟩ := F x ((le_max_left _ _).trans_lt X)
  obtain ⟨D₁,D₂,D₃⟩ := G x ((le_max_right _ _).trans_lt X)
  have r1 : 1≤‖x‖ := R1.trans ((le_max_left R S).trans X.le)
  have bR : ‖x‖^(-b)≤1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le r1 (neg_nonpos.mpr b0)
  have U (z a C:ℝ) (C0:0≤C) (h:|z-a|≤C*‖x‖^(-b)) : |z|≤|a|+C := by
    rw [show z=a+(z-a) by ring]
    exact (abs_add_le _ _).trans (add_le_add (le_refl |a|) (h.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left bR C0)))
  have Cf : |f x|≤A := U _ _ _ C0 C₂
  have Dg : |g x|≤B := U _ _ _ D0 D₂
  refine ⟨C₁.mul D₁,?_ ,?_⟩
  · rw [show f x*g x-a*c=f x*(g x-c)+(f x-a)*c by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have H₁ := mul_le_mul Cf D₂ (abs_nonneg _) A0
    have H₂ := mul_le_mul_of_nonneg_right C₂ (abs_nonneg c)
    refine (add_le_add H₁ H₂).trans ?_
    have H₃ : 0≤B*C*‖x‖^(-b) := by positivity
    unfold K
    nlinarith only [H₃]
  · intro i
    have d := norm_actual_ordinary_partial_mul f g x (endUnitAxis i) C₁ D₁
    change graphDir (endUnitAxis i) (fun y=>f y*g y) x=
      graphDir (endUnitAxis i) f x*g x+f x*graphDir (endUnitAxis i) g x at d
    rw [d]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have H₁ := mul_le_mul Cf (D₃ i) (abs_nonneg _) A0
    have H₂ := mul_le_mul (C₃ i) Dg (abs_nonneg _) (by positivity)
    refine (add_le_add H₂ H₁).trans ?_
    have H₃ : 0≤|c| *C*‖x‖^(-b-1) := by positivity
    unfold K
    nlinarith only [H₃]

theorem norm_actual_rest_relative_first_jet_sum {ι:Type*} (s:Finset ι)
    (f:ι→SpaceModel→ℝ) (a:ι→ℝ) (b:ℝ) (F:∀i∈s,NormActualRestRelativeFirstJet (f i) (a i) b) :
    NormActualRestRelativeFirstJet (fun x=>∑i∈s,f i x) (∑i∈s,a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact norm_actual_rest_relative_first_jet_const 0 b
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact norm_actual_rest_relative_first_jet_add _ _ _ _ b
      (F i (Finset.mem_insert_self _ _)) (ih (fun k K=>F k (Finset.mem_insert_of_mem K)))

theorem norm_actual_rest_relative_first_jet_reads_perturbation (f:SpaceModel→ℝ) (a b:ℝ)
    (F:NormActualRestRelativeFirstJet f a b) :
    RestActualExteriorFirstJetRate (fun x=>f x-a) b := by
  obtain ⟨R,C,_,C0,F⟩ := F
  refine ⟨R,C,C0,fun x X=>(F x X).2.1,?_⟩
  intro x X i
  change |fderiv ℝ (fun z=>f z-a) x (endUnitAxis i)|≤_
  rw [((F x X).1.hasFDerivAt.sub_const a).fderiv]
  exact (F x X).2.2 i

end
end EMClassification
#print axioms EMClassification.norm_actual_rest_relative_first_jet_const
#print axioms EMClassification.norm_actual_rest_relative_first_jet_add
#print axioms EMClassification.norm_actual_rest_relative_first_jet_mul
#print axioms EMClassification.norm_actual_rest_relative_first_jet_sum
#print axioms EMClassification.norm_actual_rest_relative_first_jet_reads_perturbation

