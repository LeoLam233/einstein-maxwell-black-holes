import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
noncomputable section
set_option autoImplicit false

local notation "P2" => ℝ×ℝ
local notation "Lin" => P2→L[ℝ]P2
local notation "Form" => P2→L[ℝ]P2→L[ℝ]ℝ

private def angularFirstAxis : P2 := (1,0)
private def angularSecondAxis : P2 := (0,1)

private theorem angular_axis_expansion (x : P2) :
    x=x.1 • angularFirstAxis+x.2 • angularSecondAxis := by
  apply Prod.ext <;> simp [angularFirstAxis,angularSecondAxis]

private theorem angular_skew_pair_reads_one_true_coefficient
    (γ : Form) (symm : ∀ x y,γ x y=γ y x) (A : Lin)
    (skew : ∀ x y,γ (A x) y+γ x (A y)=0) (x y : P2) :
    γ (A x) y=(x.1*y.2-x.2*y.1)*γ (A angularFirstAxis) angularSecondAxis := by
  let u := angularFirstAxis
  let v := angularSecondAxis
  have d (w : P2) : γ (A w) w=0 := by
    have s := skew w w
    rw [symm w (A w)] at s
    linarith only [s]
  have t : γ (A v) u= -γ (A u) v := by
    have s := skew v u
    rw [symm v (A u)] at s
    linarith only [s]
  have X : A x=x.1 • A u+x.2 • A v := by
    have Q := congrArg A (angular_axis_expansion x)
    rwa [map_add,map_smul,map_smul] at Q
  have Y : y=y.1 • u+y.2 • v := angular_axis_expansion y
  change γ (A x) y=(x.1*y.2-x.2*y.1)*γ (A u) v
  conv_lhs => rw [X,Y]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    d u,d v,t,mul_zero,zero_add,add_zero]
  ring

private theorem angular_skew_pair_zero_means_same_zero_operator
    (γ : Form) (pos : ∀ x,x≠0→0<γ x x) (symm : ∀ x y,γ x y=γ y x) (A : Lin)
    (skew : ∀ x y,γ (A x) y+γ x (A y)=0)
    (zeroRead : γ (A angularFirstAxis) angularSecondAxis=0) : A=0 := by
  apply ContinuousLinearMap.ext
  intro x
  change A x=0
  by_contra n
  have f := angular_skew_pair_reads_one_true_coefficient γ symm A skew x (A x)
  rw [zeroRead,mul_zero] at f
  exact (pos (A x) n).ne' f

/-- No distinct round sphere is used. The same positive physical
two-dimensional form makes its own two infinitesimal isometry
operators proportional, with a single constant, and the nonzero
one has its own strictly positive physical rotation frequency. -/
theorem c30rTod5_the_original_positive_two_dimensional_screen_makes_its_true_nonzero_skew_generator_and_every_other_one_share_one_angular_axis_and_rate
    (γ : Form) (pos : ∀ x,x≠0→0<γ x x) (symm : ∀ x y,γ x y=γ y x)
    (A B : Lin) (A0 : A≠0)
    (As : ∀ x y,γ (A x) y+γ x (A y)=0)
    (Bs : ∀ x y,γ (B x) y+γ x (B y)=0) :
    ∃ k ω : ℝ,0<ω ∧ B=k • A ∧ ∀ x,A (A x)=(-ω^2) • x := by
  let u := angularFirstAxis
  let v := angularSecondAxis
  let a := γ (A u) v
  let b := γ (B u) v
  have a0 : a≠0 := fun q=>A0 (angular_skew_pair_zero_means_same_zero_operator γ pos symm A As q)
  let k := b/a
  have ka : k*a=b := div_mul_cancel₀ _ a0
  have eq : B=k • A := by
    apply ContinuousLinearMap.ext
    intro x
    have Q (y : P2) : γ (B x-k • A x) y=0 := by
      rw [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      have f : γ (B x) y=(x.1*y.2-x.2*y.1)*b :=
        angular_skew_pair_reads_one_true_coefficient γ symm B Bs x y
      have e : γ (A x) y=(x.1*y.2-x.2*y.1)*a :=
        angular_skew_pair_reads_one_true_coefficient γ symm A As x y
      rw [f,e]
      calc
        _=(x.1*y.2-x.2*y.1)*(b-k*a) := by ring
        _=0 := by rw [ka,sub_self,mul_zero]
    have Z : B x-k • A x=0 := by
      by_contra n
      exact (pos _ n).ne' (Q (B x-k • A x))
    exact sub_eq_zero.mp Z
  have u0 : u≠0 := by
    intro z
    have e : (1:ℝ)=0 := congrArg Prod.fst z
    exact one_ne_zero e
  let w := A u
  have w0 : w≠0 := by
    intro z
    exact a0 (show γ w v=0 from by rw [z,map_zero,ContinuousLinearMap.zero_apply])
  have H := pos u u0
  have J := pos w w0
  have uw : γ u w=0 := by
    have s := As u u
    change γ w u+γ u w=0 at s
    rw [symm w u] at s
    linarith only [s]
  have w2 : w.2≠0 := by
    intro z
    have w' : w=w.1 • u := by apply Prod.ext <;> simp [u,angularFirstAxis,z]
    have t : w.1*γ u u=0 := by
      have e := congrArg (γ u) w'
      rw [uw,map_smul,smul_eq_mul] at e
      exact e.symm
    have w1 := (mul_eq_zero.mp t).resolve_right H.ne'
    exact w0 (Prod.ext w1 z)
  have expansion (x : P2) : ∃ c d : ℝ,x=c • u+d • w := by
    let d := x.2/w.2
    refine ⟨x.1-d*w.1,d,?_⟩
    apply Prod.ext
    · simp [u,angularFirstAxis]
    · change x.2=(x.1-d*w.1)*0+d*w.2
      rw [mul_zero,zero_add]
      exact (div_mul_cancel₀ x.2 w2).symm
  let c := γ w w/γ u u
  have cP : 0<c := div_pos J H
  have cA : c*γ u u=γ w w := div_mul_cancel₀ _ H.ne'
  have Ay : A w= -c • u := by
    let z := A w+c • u
    have zw : γ z w=0 := by
      have f := As w w
      rw [symm w (A w)] at f
      have e : γ (A w) w=0 := by linarith only [f]
      change γ (A w+c • u) w=0
      rw [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul,e,uw,mul_zero,zero_add]
    have zu : γ z u=0 := by
      have f : γ (A w) u+γ w w=0 := As w u
      change γ (A w+c • u) u=0
      rw [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,cA]
      exact f
    have z0 : z=0 := by
      by_contra nz
      obtain ⟨r,t,E⟩ := expansion z
      have f : γ z z=0 := calc
        _=γ z (r • u+t • w) := congrArg (γ z) E
        _=0 := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,zw,zu,mul_zero,mul_zero,zero_add]
      exact (pos z nz).ne' f
    change A w+c • u=0 at z0
    calc
      A w=(A w+c • u)-c • u := by abel
      _=(-c) • u := by rw [z0,zero_sub,neg_smul]
  let ω := Real.sqrt c
  have ωp : 0<ω := Real.sqrt_pos.mpr cP
  have ωsq : ω^2=c := Real.sq_sqrt cP.le
  refine ⟨k,ω,ωp,eq,fun x=>?_⟩
  obtain ⟨r,t,X⟩ := expansion x
  have Au : A u=w := rfl
  have A2u : A (A u)=(-c) • u := by rw [Au,Ay]
  have A2w : A (A w)=(-c) • w := by rw [Ay,map_smul,Au]
  simp only [ωsq,X,map_add,map_smul,A2u,A2w,smul_add,smul_smul,mul_comm]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_original_positive_two_dimensional_screen_makes_its_true_nonzero_skew_generator_and_every_other_one_share_one_angular_axis_and_rate
