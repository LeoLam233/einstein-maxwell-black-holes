import integration_tod3.PairedFluxActualOuterErnstJet
import integration_tod3.RestActualPhysicalMonopoleRays

/-! C30R's angular coordinate need not converge along an arbitrary
sequence of outer spheres. The normalized differentiated Ernst ratio
cancellation retains the same moving angular slot on both terms. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function RestHarmonic Tod4
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_outer_complex_vanishing_times_bounded
    {X : Type*} {l : Filter X} (u v : X→ℂ) (C : ℝ)
    (u₀ : Tendsto u l (𝓝 0)) (b : ∀ᶠ x in l,‖v x‖≤C) :
    Tendsto (fun x=>u x*v x) l (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have U := (continuous_norm.continuousAt.tendsto.comp u₀).mul_const C
  simp only [norm_zero,zero_mul] at U
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ U
  filter_upwards [b] with x h
  rw [sub_zero,norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem actual_outer_moving_angular_same_reciprocal_and_ratio
    {X : Type*} {l : Filter X} (U Φ A B ω : X→ℂ) (β : ℂ) (C : ℝ)
    (u : Tendsto U l (𝓝 1)) (φ : Tendsto Φ l (𝓝 β))
    (a : Tendsto (fun x=>A x+ω x) l (𝓝 0))
    (b : Tendsto (fun x=>B x+β*ω x) l (𝓝 0))
    (w : ∀ᶠ x in l,‖ω x‖≤C) :
    Tendsto (fun x=> -A x/(U x)^2-ω x) l (𝓝 0) ∧
    Tendsto (fun x=>B x/U x-Φ x*A x/(U x)^2) l (𝓝 0) := by
  have q : Tendsto (fun x=>(U x)^2) l (𝓝 1) := by simpa only [one_pow] using u.pow 2
  have h : Tendsto (fun x=>1-(U x)^2) l (𝓝 0) := by
    simpa only [sub_self] using q.const_sub (1:ℂ)
  have J := a.neg.add (actual_outer_complex_vanishing_times_bounded _ ω C h w)
  simp only [neg_zero,add_zero] at J
  have K := ((b.mul u).sub (φ.mul a)).add
    (actual_outer_complex_vanishing_times_bounded _ ω C (by
      have z := φ.sub (u.const_mul β)
      simpa only [mul_one,sub_self] using z) w)
  simp only [zero_mul,mul_zero,sub_zero,add_zero] at K
  have J' := J.div q one_ne_zero
  have K' := K.div q one_ne_zero
  simp only [zero_div] at J' K'
  have ne := u.eventually_ne (one_ne_zero : (1:ℂ)≠0)
  constructor
  · apply J'.congr'
    filter_upwards [ne] with x hx
    change (-(A x+ω x)+(1-U x^2)*ω x)/(U x)^2= -A x/(U x)^2-ω x
    field_simp [hx]
    ring
  · apply K'.congr'
    filter_upwards [ne] with x hx
    change ((B x+β*ω x)*U x-Φ x*(A x+ω x)+(Φ x-β*U x)*ω x)/(U x)^2=
      B x/U x-Φ x*A x/(U x)^2
    field_simp [hx]
    ring

theorem actual_outer_uniform_exterior_from_all_true_moving_spheres
    (P : SpaceModel→Prop)
    (obs : ∀ x : ℝ→SpaceModel,(∀ᶠ r in atTop,‖x r‖=r)→∀ᶠ r in atTop,P (x r))
    (e : SpaceModel) (e₁ : ‖e‖=1) :
    ∃ R : ℝ,∀ x : SpaceModel,R≤‖x‖→P x := by
  classical
  let x (r : ℝ) : SpaceModel :=
    if h : ∃ y : SpaceModel,‖y‖=r ∧ ¬P y then Classical.choose h else r • e
  have rad : ∀ᶠ r in atTop,‖x r‖=r := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r h
    unfold x
    split
    · rename_i q
      exact (Classical.choose_spec q).1
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h,e₁,mul_one]
  obtain ⟨R,H⟩ := eventually_atTop.mp (obs x rad)
  refine ⟨R,fun y h=>?_⟩
  by_contra hP
  have q : ∃ z : SpaceModel,‖z‖=‖y‖ ∧ ¬P z := ⟨y,rfl,hP⟩
  have p := H ‖y‖ h
  unfold x at p
  rw [dite_eq_left q] at p
  exact (Classical.choose_spec q).2 p

#print axioms actual_outer_complex_vanishing_times_bounded
#print axioms actual_outer_moving_angular_same_reciprocal_and_ratio
#print axioms actual_outer_uniform_exterior_from_all_true_moving_spheres
end
end EMClassification.Tod3.SwitchedFlux