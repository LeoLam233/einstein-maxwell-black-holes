import C30RTod5TheActualTwoDimensionalPositiveScreenPaysItsSmoothOriginalWeakEnergyFactorAndLiteralWeightedDriftPairing
import C30RTod5TheSamePhysicalAngularEnergyControlsBothTrueEuclideanCutoffDerivativesR3

namespace EMClassification.Tod4
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)

/-- Compactness of the same true angular room makes its own
positive dual screen uniformly elliptic, measured in its two
actual real covariance columns, not an independent metric. -/
theorem c30rTod5_one_compact_original_angular_screen_has_a_single_strict_ellipticity_constant_for_its_written_dual_metric
    (K:Set Ω)(Kc:IsCompact K)(Kn:K.Nonempty)
    (a b c:Ω→ℝ)(ac:ContinuousOn a K)(bc:ContinuousOn b K)(cc:ContinuousOn c K)
    (pos:∀x∈K,∀v:Ω,v≠0→0<c30rTod5ActualScreenDualPair (a x) (b x) (c x) v v) :
    ∃ l>0,∀x∈K,∀v:Ω,l*(v.1^2+v.2^2)≤c30rTod5ActualScreenDualPair (a x) (b x) (c x) v v := by
  classical
  let J:Set Ω:={v|v.1^2+v.2^2=1}
  have Jm:IsClosed J:=isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have inBox:J⊆Icc (-1:ℝ) 1×ˢIcc (-1:ℝ) 1:=by
    intro v hv
    change v.1^2+v.2^2=1 at hv
    have h₁:|v.1|≤1:=by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs]
      nlinarith only [hv,sq_nonneg v.2]
    have h₂:|v.2|≤1:=by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs]
      nlinarith only [hv,sq_nonneg v.1]
    exact ⟨abs_le.mp h₁,abs_le.mp h₂⟩
  have Jc:IsCompact J:=(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset Jm inBox
  have Jn:J.Nonempty:=⟨(1,0),by norm_num [J]⟩
  let f(z:Ω×Ω):=c30rTod5ActualScreenDualPair (a z.1) (b z.1) (c z.1) z.2 z.2
  have af:ContinuousOn (fun z:Ω×Ω=>a z.1) (K×ˢJ):=
    ac.comp continuous_fst.continuousOn (fun _ h=>h.1)
  have bf:ContinuousOn (fun z:Ω×Ω=>b z.1) (K×ˢJ):=
    bc.comp continuous_fst.continuousOn (fun _ h=>h.1)
  have cf:ContinuousOn (fun z:Ω×Ω=>c z.1) (K×ˢJ):=
    cc.comp continuous_fst.continuousOn (fun _ h=>h.1)
  have x:ContinuousOn (fun z:Ω×Ω=>z.2.1) (K×ˢJ):=(continuous_fst.comp continuous_snd).continuousOn
  have y:ContinuousOn (fun z:Ω×Ω=>z.2.2) (K×ˢJ):=(continuous_snd.comp continuous_snd).continuousOn
  have fo:ContinuousOn f (K×ˢJ):=
    (((af.mul x).mul x).add (bf.mul ((x.mul y).add (y.mul x)))).add ((cf.mul y).mul y)
  obtain ⟨z,zz,mm⟩:=(Kc.prod Jc).exists_isMinOn (Kn.prod Jn) fo
  have zn:z.2≠0:=by
    intro h
    have t:z.2.1^2+z.2.2^2=1:=zz.2
    simp [h] at t
  refine ⟨f z,pos z.1 zz.1 z.2 zn,?_⟩
  intro x hx v
  by_cases vz:v=0
  · simp [vz,c30rTod5ActualScreenDualPair]
  · have qp:0<v.1^2+v.2^2:=by
      by_cases hv:v.1=0
      · have h₂:v.2≠0:=fun h=>vz (Prod.ext hv h)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv) (sq_nonneg _)
    let n:=Real.sqrt (v.1^2+v.2^2)
    have np:0<n:=Real.sqrt_pos.2 qp
    have ns:n^2=v.1^2+v.2^2:=Real.sq_sqrt qp.le
    let w:Ω:=(v.1/n,v.2/n)
    have memJ:w∈J:=by
      change (v.1/n)^2+(v.2/n)^2=1
      rw [div_pow,div_pow,←add_div,ns,div_self qp.ne']
    have low:f z≤f (x,w):=mm ⟨hx,memJ⟩
    have same:f (x,v)=n^2*f (x,w):=by
      dsimp only [f,w,c30rTod5ActualScreenDualPair]
      field_simp [np.ne'] <;> ring
    change f z*(v.1^2+v.2^2)≤f (x,v)
    rw [←ns,same,mul_comm (f z)]
    exact mul_le_mul_of_nonneg_left low (sq_nonneg n)

/-- Only the energy actually supplied by the finite partition is used:
the gradient terms carry chi (not the uncut energy of the whole chart).
The two derivatives of the exact localized scalar are controlled using
chi squared at most chi. -/
theorem c30rTod5_the_true_weighted_angular_energy_controls_the_exact_two_localized_trial_derivatives
    {X:Type*}[MeasurableSpace X](ν:Measure X)
    (u du₁ du₂ χ dχ₁ dχ₂ ρ eng D₁ D₂:X→ℝ)
    (δ l B P K:ℝ)(δp:0<δ)(lp:0<l)(Bp:0≤B)
    (dp:∀ᵐ x ∂ν,δ≤ρ x)
    (en:∀ᵐ x ∂ν,l*(du₁ x^2+du₂ x^2)≤eng x)
    (χprice:∀ᵐ x ∂ν,χ x∈Icc (0:ℝ) 1∧|dχ₁ x|≤B∧|dχ₂ x|≤B)
    (prod:∀ᵐ x ∂ν,D₁ x=χ x*du₁ x+u x*dχ₁ x∧D₂ x=χ x*du₂ x+u x*dχ₂ x)
    (L₂:Integrable (fun x=>ρ x*(u x)^2) ν)
    (G₂:Integrable (fun x=>ρ x*(χ x*eng x)) ν)
    (b₁:Integrable (fun x=>(D₁ x)^2) ν)(b₂:Integrable (fun x=>(D₂ x)^2) ν)
    (Lbd:(∫ x,ρ x*(u x)^2 ∂ν)≤K)
    (Gbd:(∫ x,ρ x*(χ x*eng x) ∂ν)≤P) :
    (∫ x,(D₁ x)^2 ∂ν)+(∫ x,(D₂ x)^2 ∂ν)≤(2/(δ*l))*P+(4*B^2/δ)*K := by
  have weighted:∀ᵐ x ∂ν,l*((χ x*du₁ x)^2+(χ x*du₂ x)^2)≤χ x*eng x:=by
    filter_upwards [en,χprice] with x ee w
    have ch:χ x^2≤χ x:=by nlinarith only [mul_nonneg w.1.1 (sub_nonneg.mpr w.1.2)]
    have ep:0≤eng x:=(mul_nonneg lp.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans ee
    calc
      _=χ x^2*(l*(du₁ x^2+du₂ x^2)):=by ring
      _≤χ x^2*eng x:=mul_le_mul_of_nonneg_left ee (sq_nonneg _)
      _≤_:=mul_le_mul_of_nonneg_right ch ep
  have costs:∀ᵐ x ∂ν,(1:ℝ)∈Icc (0:ℝ) 1∧|dχ₁ x|≤B∧|dχ₂ x|≤B:=
    χprice.mono (fun _ h=>⟨⟨zero_le_one,le_rfl⟩,h.2⟩)
  have pro:∀ᵐ x ∂ν,
      D₁ x=1*(χ x*du₁ x)+u x*dχ₁ x ∧ D₂ x=1*(χ x*du₂ x)+u x*dχ₂ x := by
    simpa only [one_mul] using prod
  exact c30rTod5_the_actual_positive_density_and_dual_screen_ellipticity_control_the_two_cutoff_derivatives_on_that_same_patch
    ν u (fun x=>χ x*du₁ x) (fun x=>χ x*du₂ x) (fun _=>1) dχ₁ dχ₂ ρ
    (fun x=>χ x*eng x) D₁ D₂ δ l B P K δp lp Bp dp weighted costs pro L₂ G₂ b₁ b₂ Lbd Gbd

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_compact_original_angular_screen_has_a_single_strict_ellipticity_constant_for_its_written_dual_metric
#print axioms EMClassification.Tod4.c30rTod5_the_true_weighted_angular_energy_controls_the_exact_two_localized_trial_derivatives