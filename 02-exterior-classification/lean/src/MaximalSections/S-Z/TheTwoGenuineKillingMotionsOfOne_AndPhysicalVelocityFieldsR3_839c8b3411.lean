import C30RTod5TheSameActualCommutingAngularFlowsUseOneCommonPhysicalFixedMarkAndOneFirstJetR3
import C30RTod5TheSamePositiveAngularFirstJetsOwnOneEffectiveNormalizedCircleAndTheExactOtherFlowRateR2
import C30RTod5TheOriginalJointlySmoothAngularFlowPaysItsOwnDifferentiableFixedPoleJetGroupAndTrueSkewGeneratorR7

namespace EMClassification.Tod4
open Set Function Filter Manifold C30RSeatEnds
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

local notation "A2" => ℝ×ℝ
local notation "Ia" => 𝓘(ℝ,A2)
local notation "It" => 𝓘(ℝ,ℝ)
local notation "EndA" => A2→L[ℝ]A2
local notation "FormA" => A2→L[ℝ]A2→L[ℝ]ℝ

variable {C : Type*} [TopologicalSpace C] [ChartedSpace A2 C] [IsManifold Ia ∞ C] [T2Space C]

private theorem trueAngularActionVelocityRescalesInItsSamePhysicalTangent
    (f : ℝ→C) (fs : ContMDiff It Ia ∞ f) (a : ℝ) :
    (mfderiv It Ia (fun t : ℝ=>f (a*t)) (0:ℝ) (1:ℝ) : A2)=
      a • (mfderiv It Ia f (0:ℝ) (1:ℝ) : A2) := by
  let s : ℝ→ℝ := fun t=>a*t
  have sd : HasDerivAt s a 0 := by
    simpa only [s,id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul a
  have d := mfderiv_comp (I:=It) (I':=It) (I'':=Ia) (0:ℝ)
    (f:=s) (g:=f) (fs.mdifferentiableAt (by simp)) (sd.differentiableAt.mdifferentiableAt)
  have s0 : s 0=0 := mul_zero a
  rw [s0,mfderiv_eq_fderiv,sd.hasFDerivAt.fderiv] at d
  have D := congrArg (fun L : ℝ→L[ℝ]A2=>L (1:ℝ)) d
  change (mfderiv It Ia (fun t : ℝ=>f (a*t)) 0 (1:ℝ) : A2) =
    (mfderiv It Ia f 0 ((1:ℝ) • a) : A2) at D
  rw [one_smul] at D
  refine D.trans ?_
  let L : ℝ→L[ℝ]A2 := mfderiv It Ia f (0:ℝ)
  change L a=a • L 1
  have h : a • (1:ℝ)=a := by change a*1=a; ring
  exact (congrArg L h.symm).trans (L.map_smul a (1:ℝ))

/-- The shared angular circle of the two original commuting Killing flows on
one real connected positive section. The normalized evolution is an actual
isometry of the given metric, has exact 2πℤ kernel, and recovers both true
velocity fields in their own original tangent spaces. No round metric,
alternative angular chart, or choice of a second stationary action enters. -/
theorem c30rTod5_the_two_actual_angular_Killing_actions_have_one_effective_circle_and_exact_native_velocity_multipliers
    (conn : IsConnected (univ : Set C))
    (γ : C→FormA) (G : C→A2→FormA)
    (positive : ∀ p v,v≠0→0<γ p v v) (symm : ∀ p v w,γ p v w=γ p w v)
    (read : ∀ p q,q∈(chartAt A2 p).source→∀ v w,γ q v w=G p (chartAt A2 p q)
      (mfderiv Ia Ia (chartAt A2 p) q v) (mfderiv Ia Ia (chartAt A2 p) q w))
    (smooth : ∀ p x,x∈(chartAt A2 p).target→ContDiffAt ℝ ∞ (G p) x)
    (P Q : ℝ→C→C)
    (pG : ∀ s t x,P (s+t) x=P s (P t x)) (qG : ∀ s t x,Q (s+t) x=Q s (Q t x))
    (p0 : ∀ x,P 0 x=x) (q0 : ∀ x,Q 0 x=x)
    (pS : ContMDiff (ModelWithCorners.prod It Ia) Ia ∞ (fun z : ℝ×C=>P z.1 z.2))
    (qS : ContMDiff (ModelWithCorners.prod It Ia) Ia ∞ (fun z : ℝ×C=>Q z.1 z.2))
    (pIso : ∀ s q u v,γ (P s q) (mfderiv Ia Ia (P s) q u) (mfderiv Ia Ia (P s) q v)=γ q u v)
    (qIso : ∀ s q u v,γ (Q s q) (mfderiv Ia Ia (Q s) q u) (mfderiv Ia Ia (Q s) q v)=γ q u v)
    (comm : ∀ s t x,P s (Q t x)=Q t (P s x))
    (move : ∃ s x,P s x≠x) (p : C)
    (pole : deriv (fun s : ℝ=>chartAt A2 p (P s p)) 0=0) :
    ∃ (a k : ℝ) (Z : ℝ→C→C),0<a ∧
      (∀ t x,Z t x=P (t/a) x) ∧
      (∀ s t x,Z (s+t) x=Z s (Z t x)) ∧ (∀ x,Z 0 x=x) ∧
      ContMDiff (ModelWithCorners.prod It Ia) Ia ∞ (fun z : ℝ×C=>Z z.1 z.2) ∧
      (∀ t x u v,γ (Z t x) (mfderiv Ia Ia (Z t) x u) (mfderiv Ia Ia (Z t) x v)=γ x u v) ∧
      (∀ s x,P s x=Z (a*s) x ∧ Q s x=Z ((a*k)*s) x) ∧
      (∀ t,(∀ x,Z t x=x)↔∃ n : ℤ,t=(n:ℝ)*(2*Real.pi)) ∧
      ∀ x,
        (mfderiv It Ia (fun t=>P t x) (0:ℝ) (1:ℝ) : A2)=
          a • (mfderiv It Ia (fun t=>Z t x) (0:ℝ) (1:ℝ) : A2) ∧
        (mfderiv It Ia (fun t=>Q t x) (0:ℝ) (1:ℝ) : A2)=
          (a*k) • (mfderiv It Ia (fun t=>Z t x) (0:ℝ) (1:ℝ) : A2) := by
  obtain ⟨F,extension⟩ :=
    c30rTod5_two_commuting_true_isometry_flows_of_the_same_smooth_physical_screen_have_a_common_pole_and_are_determined_there_by_their_actual_angular_first_jets
      conn γ G positive symm read smooth P Q pG qG p0 q0 pS qS pIso qIso comm move p pole
  let J : ℝ→EndA := fun t=>mfderiv Ia Ia (P t) p
  let K : ℝ→EndA := fun t=>mfderiv Ia Ia (Q t) p
  let A : EndA := deriv J 0
  let B : EndA := deriv K 0
  have pI (t : ℝ) (u v : A2) : γ p (J t u) (J t v)=γ p u v := by
    have V : γ (P t p) (J t u) (J t v)=γ p u v := pIso t p u v
    have E := congrArg (fun y=>γ y (J t u) (J t v)) (F t).1
    exact E.symm.trans V
  have qI (t : ℝ) (u v : A2) : γ p (K t u) (K t v)=γ p u v := by
    have V : γ (Q t p) (K t u) (K t v)=γ p u v := qIso t p u v
    have E := congrArg (fun y=>γ y (K t u) (K t v)) (F t).2
    exact E.symm.trans V
  obtain ⟨JD,J0,JG,As⟩ :=
    c30rTod5_the_same_genuine_smooth_angular_action_has_its_own_fixed_pole_linear_group_and_skew_time_derivative
      P p pG p0 pS (fun t=>(F t).1) (γ p) pI
  obtain ⟨KD,K0,KG,Bs⟩ :=
    c30rTod5_the_same_genuine_smooth_angular_action_has_its_own_fixed_pole_linear_group_and_skew_time_derivative
      Q p qG q0 qS (fun t=>(F t).2) (γ p) qI
  have As' (x y : A2) : γ p (A x) y+γ p x (A y)=0 := As x y
  have Bs' (x y : A2) : γ p (B x) y+γ p x (B y)=0 := Bs x y
  have jzero : J 0=1 := J0
  have kzero : K 0=1 := K0
  obtain ⟨triv,identify⟩ :=
    c30rTod5_the_two_actual_linear_angular_groups_share_the_exact_same_effective_circle_and_their_measured_flow_rates
      (γ p) (positive p) (symm p) J K JG KG jzero kzero A B JD KD As' Bs'
  have sm (t : ℝ) : ContMDiff Ia Ia ∞ (P t) := pS.comp (contMDiff_const.prodMk contMDiff_id)
  have body (t : ℝ) (T : J t=1) (x : C) : P t x=x := by
    have d : mfderiv Ia Ia (P t) p=ContinuousLinearMap.id ℝ A2 := T
    exact an_original_smooth_physical_angular_isometry_with_one_fixed_first_jet_fixes_its_entire_real_connected_component
      γ G positive symm read smooth (P t) (sm t) (pIso t) univ conn p (mem_univ _) (F t).1 d x (mem_univ _)
  have A0 : A≠0 := by
    intro e
    obtain ⟨t,x,m⟩ := move
    exact m (body t (triv e t) x)
  obtain ⟨a,k,a₀,_,L,ker⟩ := identify A0
  let Z (t : ℝ) := P (t/a)
  have track : ∀ s x,Q s x=P (k*s) x := extension k (fun t=>(L t).symm)
  have source : ContMDiff It It ∞ (fun t : ℝ=>t/a) :=
    (contDiff_id.div_const a).contMDiff
  have input : ContMDiff (ModelWithCorners.prod It Ia) (ModelWithCorners.prod It Ia) ∞
      (fun z : ℝ×C=>(z.1/a,z.2)) :=
    (source.comp contMDiff_fst).prodMk contMDiff_snd
  have Zs : ContMDiff (ModelWithCorners.prod It Ia) Ia ∞ (fun z : ℝ×C=>Z z.1 z.2) :=
    pS.comp input
  have value (s : ℝ) (x : C) : P s x=Z (a*s) x ∧ Q s x=Z ((a*k)*s) x := by
    change P s x=P ((a*s)/a) x ∧ Q s x=P (((a*k)*s)/a) x
    rw [show (a*s)/a=s by field_simp,show ((a*k)*s)/a=k*s by field_simp]
    exact ⟨rfl,track s x⟩
  refine ⟨a,k,Z,a₀,fun _ _=>rfl,?_,?_,Zs,(fun t=>pIso (t/a)),value,?_,?_⟩
  · intro s t x
    change P ((s+t)/a) x=P (s/a) (P (t/a) x)
    rw [add_div,pG]
  · intro x
    change P (0/a) x=x
    rw [zero_div,p0]
  · intro t
    rw [←ker]
    constructor
    · intro e
      have pe : P (t/a)=id := funext e
      change mfderiv Ia Ia (P (t/a)) p=_
      rw [pe,mfderiv_id] <;> rfl
    · exact body (t/a)
  · intro x
    let g (t : ℝ) := Z t x
    have gs : ContMDiff It Ia ∞ g := Zs.comp (contMDiff_id.prodMk contMDiff_const)
    have v₁ : (fun s=>P s x)=(fun s=>g (a*s)) := funext (fun t=>(value t x).1)
    have v₂ : (fun s=>Q s x)=(fun s=>g ((a*k)*s)) := funext (fun t=>(value t x).2)
    rw [v₁,v₂]
    exact ⟨trueAngularActionVelocityRescalesInItsSamePhysicalTangent g gs a,
      trueAngularActionVelocityRescalesInItsSamePhysicalTangent g gs (a*k)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_two_actual_angular_Killing_actions_have_one_effective_circle_and_exact_native_velocity_multipliers
