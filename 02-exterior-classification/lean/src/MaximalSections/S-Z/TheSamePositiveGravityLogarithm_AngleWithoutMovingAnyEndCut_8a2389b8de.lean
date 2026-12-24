import C30RTod5TheTrueClockZeroCorotatingLogarithmIsSmoothInBothDirectionsInTheSameOriginalOrbitAtlas

namespace EMClassification.Tod4
open Set Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The ordinary Gaussian raw logarithm s=-log r is not the Rindler
logarithm. At the same positive surface gravity, the Rindler radius is
sqrt(2r/κ). On the clock-zero slice the material time is -s/(2κ),
so the old zero-material reference angle has to move by that time. -/
def c30rTod5ActualRindlerClockZeroRebase
    {C:Type*}[TopologicalSpace C](κ:ℝ)(P:ℝ→C→C)
    (pc:Continuous (fun z:ℝ×C=>P z.1 z.2))(p₀:∀y,P 0 y=y)
    (pa:∀s t y,P (s+t) y=P s (P t y)):(ℝ×C)≃ₜ(ℝ×C) where
  toFun z:=((z.1+Real.log (κ/2))/2,P (-(z.1/(2*κ))) z.2)
  invFun z:=(2*z.1-Real.log (κ/2),P ((2*z.1-Real.log (κ/2))/(2*κ)) z.2)
  left_inv z:=by
    dsimp only
    rw [show 2*((z.1+Real.log (κ/2))/2)-Real.log (κ/2)=z.1 by ring]
    rw [←pa,add_neg_cancel,p₀]
  right_inv z:=by
    dsimp only
    rw [show (2*z.1-Real.log (κ/2)+Real.log (κ/2))/2=z.1 by ring]
    rw [←pa,neg_add_cancel,p₀]
  continuous_toFun:=by
    have a:Continuous (fun z:ℝ×C=>-(z.1/(2*κ))):=by fun_prop
    exact (by fun_prop : Continuous (fun z:ℝ×C=>(z.1+Real.log (κ/2))/2)).prodMk (pc.comp (a.prodMk continuous_snd))
  continuous_invFun:=by
    have a:Continuous (fun z:ℝ×C=>(2*z.1-Real.log (κ/2))/(2*κ)):=by fun_prop
    exact (by fun_prop : Continuous (fun z:ℝ×C=>2*z.1-Real.log (κ/2))).prodMk (pc.comp (a.prodMk continuous_snd))

theorem c30rTod5_the_same_positive_gravity_zero_clock_angular_rebase_is_smooth_with_its_exact_inverse
    {C E V:Type*}[TopologicalSpace C][NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace V]
    [ChartedSpace V C](I:ModelWithCorners ℝ E V)[IsManifold I ∞ C]
    (κ:ℝ)(P:ℝ→C→C)
    (ps:ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun z:ℝ×C=>P z.1 z.2))
    (p₀:∀y,P 0 y=y)(pa:∀s t y,P (s+t) y=P s (P t y)):
    let G:=c30rTod5ActualRindlerClockZeroRebase κ P ps.continuous p₀ pa
    ContMDiff (𝓘(ℝ,ℝ).prod I) (𝓘(ℝ,ℝ).prod I) ∞ G ∧
      ContMDiff (𝓘(ℝ,ℝ).prod I) (𝓘(ℝ,ℝ).prod I) ∞ G.symm := by
  intro G
  let K:=𝓘(ℝ,ℝ).prod I
  have fs:ContMDiff K 𝓘(ℝ,ℝ) ∞ (fun z:ℝ×C=>z.1):=contMDiff_fst
  have ss:ContMDiff K I ∞ (fun z:ℝ×C=>z.2):=contMDiff_snd
  have a:ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun s:ℝ=>-(s/(2*κ))):=by
    apply contMDiff_iff_contDiff.mpr;fun_prop
  have b:ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun s:ℝ=>(s+Real.log (κ/2))/2):=by
    apply contMDiff_iff_contDiff.mpr;fun_prop
  have a':ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun s:ℝ=>(2*s-Real.log (κ/2))/(2*κ)):=by
    apply contMDiff_iff_contDiff.mpr;fun_prop
  have b':ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun s:ℝ=>2*s-Real.log (κ/2)):=by
    apply contMDiff_iff_contDiff.mpr;fun_prop
  exact ⟨(b.comp fs).prodMk (ps.comp ((a.comp fs).prodMk ss)),
    (b'.comp fs).prodMk (ps.comp ((a'.comp fs).prodMk ss))⟩

theorem c30rTod5_the_actual_positive_gravity_cap_radius_and_its_zero_time_lie_on_the_same_raw_gaussian_radius
    (κ b:ℝ)(kp:0<κ):
    let s:=2*b-Real.log (κ/2)
    let r:=Real.exp (-s)
    let v:= -(s/(2*κ))
    r=(κ/2)*(Real.exp (-b))^2 ∧
    Real.sqrt (2*r/κ)=Real.exp (-b) ∧
    v-(2*κ)⁻¹*Real.log r=0 := by
  intro s r v
  have h:0<κ/2:=div_pos kp (by norm_num)
  have rr:r=(κ/2)*(Real.exp (-b))^2:=by
    dsimp only [r,s]
    rw [show -(2*b-Real.log (κ/2))=Real.log (κ/2)+((-b)+(-b)) by ring,
      Real.exp_add,Real.exp_log h,Real.exp_add,pow_two]
  have sq:2*r/κ=(Real.exp (-b))^2:=by rw [rr];field_simp [kp.ne'] <;> ring
  refine ⟨rr,by rw [sq,Real.sqrt_sq (Real.exp_pos _).le],?_⟩
  dsimp only [v,r]
  rw [Real.log_exp,div_eq_mul_inv]
  ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_positive_gravity_zero_clock_angular_rebase_is_smooth_with_its_exact_inverse
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_gravity_cap_radius_and_its_zero_time_lie_on_the_same_raw_gaussian_radius
