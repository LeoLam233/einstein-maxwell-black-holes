import C30RTod5TheActualPositiveScreenHasOneSkewAngularAxisAndItsLiteralNonzeroRotationRateR3
import C30RTod5TheActualAngularFirstJetOneParameterGroupFollowsItsTrueSingleRotationRateR4

namespace EMClassification.Tod4
open Set Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "A2" => ℝ×ℝ
local notation "EndA" => A2→L[ℝ]A2
local notation "FormA" => A2→L[ℝ]A2→L[ℝ]ℝ

private theorem zeroTrueSpatialJetGeneratorMakesAllTimeJetsIdentity
    (J : ℝ→EndA) (JG : ∀ s t,J (s+t)=J s*J t) (J0 : J 0=1)
    (JA : HasDerivAt J (0:EndA) 0) (t : ℝ) : J t=1 := by
  have D (s : ℝ) : HasDerivAt J 0 s := by
    have z : HasDerivAt J 0 (s-s) := by rw [sub_self]; exact JA
    have ds := (HasDerivAt.comp_sub_const s s z).const_mul (J s)
    change HasDerivAt (fun x=>J s*J (x-s)) _ s at ds
    have eq : (fun x=>J s*J (x-s))=J := by
      funext x
      rw [←JG,show s+(x-s)=x by ring]
    simpa only [eq,mul_zero] using ds
  let g (a : ℝ) := J (a*t)
  have dg (s : ℝ) : HasDerivAt g 0 s := by
    have R : HasDerivAt (fun a : ℝ=>a*t) t s := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id s).mul_const t
    have E := (D (s*t)).scomp s R
    change HasDerivAt (fun a=>J (a*t)) (t • (0:EndA)) s at E
    simpa only [g,smul_zero] using E
  have M := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=g) (fun s _=>(dg s).hasDerivWithinAt)
      (fun s _=>le_of_eq (norm_zero : ‖(0:EndA)‖=0))
  have df : ‖J t-1‖≤0 := by simpa only [g,one_mul,zero_mul,J0] using M
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm df (norm_nonneg _)))

/-- The infinitesimal slopes and the period have their actual physical
meaning: at the same genuine fixed tangent plane no two angular Killing
first jets generate different circles. The full phase kernel of the
normalized nontrivial rotation is exactly 2πℤ, not merely a return time. -/
theorem c30rTod5_the_two_actual_linear_angular_groups_share_the_exact_same_effective_circle_and_their_measured_flow_rates
    (γ : FormA) (pos : ∀ x,x≠0→0<γ x x) (sym : ∀ x y,γ x y=γ y x)
    (J K : ℝ→EndA) (JG : ∀ s t,J (s+t)=J s*J t) (KG : ∀ s t,K (s+t)=K s*K t)
    (J0 : J 0=1) (K0 : K 0=1) (A B : EndA)
    (JA : HasDerivAt J A 0) (KB : HasDerivAt K B 0)
    (As : ∀ x y,γ (A x) y+γ x (A y)=0) (Bs : ∀ x y,γ (B x) y+γ x (B y)=0) :
    (A=0→∀ t,J t=1) ∧
    (A≠0→∃ (rate k : ℝ),0<rate∧B=k • A ∧
      (∀ t,K t=J (k*t)) ∧
      ∀ t,J (t/rate)=1↔∃ n : ℤ,t=(n:ℝ)*(2*Real.pi)) := by
  refine ⟨fun h=>zeroTrueSpatialJetGeneratorMakesAllTimeJetsIdentity J JG J0 (h ▸ JA),?_⟩
  intro nz
  obtain ⟨k,a,a₀,Ke,sq⟩ :=
    c30rTod5_the_original_positive_two_dimensional_screen_makes_its_true_nonzero_skew_generator_and_every_other_one_share_one_angular_axis_and_rate
      γ pos sym A B nz As Bs
  have Aq : A*A= (-(a^2)) • (1:EndA) := by
    apply ContinuousLinearMap.ext
    intro x
    change A (A x)=(-(a^2)) • x
    convert sq x using 2 <;> ring
  have j : ∀ t,J t=c30rTod5ActualAngularJetRotation A a t := by
    have Jd : HasDerivAt J ((1:ℝ) • A) 0 := by rwa [one_smul]
    have H := c30rTod5_the_same_actual_angular_first_jet_group_is_its_literal_rotation_at_every_time
      A a a₀ Aq J JG J0 1 Jd
    intro t
    simpa only [one_mul] using H t
  have kEq : ∀ t,K t=J (k*t) := by
    intro t
    rw [j]
    exact c30rTod5_the_same_actual_angular_first_jet_group_is_its_literal_rotation_at_every_time
      A a a₀ Aq K KG K0 k (Ke ▸ KB) t
  refine ⟨a,k,a₀,Ke,kEq,fun t=>?_⟩
  have timed : a*(t/a)=t := by field_simp
  have form : J (t/a)=Real.cos t • (1:EndA)+(Real.sin t/a) • A := by
    rw [j,c30rTod5ActualAngularJetRotation,timed]
  let x : A2 := (1,0)
  have x₀ : x≠0 := by
    intro h
    have e := congrArg Prod.fst h
    change (1:ℝ)=0 at e
    norm_num at e
  have hx : 0<γ x x := pos x x₀
  have Ax : γ (A x) x=0 := by
    have e := As x x
    rw [sym x (A x)] at e
    linarith only [e]
  have ci : J (t/a)=1↔Real.cos t=1 := by
    constructor
    · intro z
      rw [form] at z
      have e := congrArg (fun L : EndA=>γ (L x) x) z
      change γ (Real.cos t • x+(Real.sin t/a) • A x) x=γ x x at e
      simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,Ax,mul_zero,add_zero] at e
      exact (mul_right_cancel₀ hx.ne' (e.trans (one_mul _).symm))
    · intro z
      have sine : Real.sin t=0 := by
        have h := Real.sin_sq_add_cos_sq t
        rw [z] at h
        nlinarith only [h]
      rw [form,z,sine,zero_div,zero_smul,one_smul,add_zero]
  rw [ci]
  constructor
  · intro C
    obtain ⟨n,e⟩ := (Real.cos_eq_one_iff t).mp C
    exact ⟨n,by first | exact e | exact e.symm⟩
  · rintro ⟨n,e⟩
    apply (Real.cos_eq_one_iff t).mpr
    exact ⟨n,by first | exact e | exact e.symm⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_two_actual_linear_angular_groups_share_the_exact_same_effective_circle_and_their_measured_flow_rates
