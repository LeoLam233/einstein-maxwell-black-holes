import C30RTod5BothActualRoundedEndPowerProfilesKeepTheTrueReferenceHeightAndTheUniformPhysicalRadiusBoundR2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- A fixed genuine reference sphere can be put beyond any paid
tail threshold, simultaneously within the two required normalized
slope apertures. The radius and the upper bound do not vary with
later cuts. Both physical topologies retain their own angular
label at the reference sphere. -/
theorem c30rTod5_one_fixed_original_reference_sphere_in_the_same_log_end_pays_both_rounded_power_profiles_for_all_later_cuts
    {Q Y:Type*}[TopologicalSpace Q][TopologicalSpace Y][CompactSpace Y]
    (e:OpenPartialHomeomorph Q (ℝ×Y))(start κ d:ℝ)(kp:0≤κ)(dp:0<d)
    (tail:∀s>start,∀y:Y,(s,y)∈e.target):
    ∃ b:ℝ, start<b ∧ Real.exp (-b)<d ∧
      let r₀:=Real.exp (-b)
      let K:=e.symm '' ({b}×ˢ(univ:Set Y))
      IsCompact K ∧ (∀q∈e.source,(e q).1=b→q∈K) ∧
      ∀(c B:ℝ), b+Real.log 4<c→
      let ε:=4*Real.exp (-c)
      let R:=2*r₀
      let x:=c30rTod5PhysicalSignedEndRadius ε
      let pow:=if κ=0 then -(1/2:ℝ) else 1/2
      let β:=fun r=> if κ=0 then B+(r^pow-r₀^pow) else B+(r₀^pow-r^pow)
      ∃u h:ℝ→ℝ,
        ContDiffOn ℝ ∞ h (Ioo (-R) R) ∧
        (∀s∈Ioo (-R) R,h (-s)=h s) ∧
        EqOn h (fun s=>β (ε/4+s)) (Ioo (3*ε/16) R) ∧ h (r₀-Real.exp (-c))=B ∧
        (∀r∈Icc (Real.exp (-c)) r₀,
          h (r-Real.exp (-c))≤(if κ=0 then B+17*r^(-(1/2:ℝ)) else B+5*r₀^(1/2:ℝ))) ∧
        ∀s∈Ioo (-R) R,0<x s ∧
          (if κ=0 then 0<1-(x s)^4*(deriv h s)^2 ∧
            (x s)^3*deriv h s/Real.sqrt (1-(x s)^4*(deriv h s)^2)=u s
          else 0<1-(κ*x s)^2*(deriv h s)^2 ∧
            (κ*x s)^2*deriv h s/Real.sqrt (1-(κ*x s)^2*(deriv h s)^2)=u s) ∧ deriv u s<0 := by
  let v:=max (1:ℝ) κ
  have vp:0<v:=zero_lt_one.trans_le (le_max_left _ _)
  let r₁:=min d (1/(4*v^2))
  have rp:0<r₁:=lt_min dp (div_pos zero_lt_one (mul_pos (by norm_num) (sq_pos_of_pos vp)))
  let b:=max start (-Real.log r₁)+1
  have ab:start<b:=(le_max_left _ _).trans_lt (lt_add_one _)
  have lb:-Real.log r₁<b:=(le_max_right _ _).trans_lt (lt_add_one _)
  have rsmall:Real.exp (-b)<r₁:=by
    rw [←Real.exp_log rp]
    apply Real.exp_lt_exp.mpr
    linarith only [lb]
  refine ⟨b,ab,rsmall.trans_le (min_le_left _ _),?_⟩
  intro r₀ K
  have R0:0<r₀:=Real.exp_pos _
  have W:({b}×ˢ(univ:Set Y))⊆e.target:=by
    rintro ⟨v,y⟩ ⟨vB,_⟩
    have eq:v=b:=vB
    rw [eq]
    exact tail b ab y
  have Kc:IsCompact K:=((isCompact_singleton (x:=b)).prod (isCompact_univ (X:=Y))).image_of_continuousOn
    (e.continuousOn_symm.mono W)
  refine ⟨Kc,?_,?_⟩
  · intro q qs qb
    exact ⟨e q,⟨qb,mem_univ _⟩,e.left_inv qs⟩
  intro c B late ε R x pow β
  have ep:0<ε:=mul_pos (by norm_num) (Real.exp_pos _)
  have factor:ε/4=Real.exp (-c):=by dsimp only [ε];ring
  have er:ε<r₀:=by
    have f:Real.exp (-(c-Real.log 4))=ε:=by rw [neg_sub,Real.exp_sub,Real.exp_log (by norm_num)];dsimp only [ε];rw [Real.exp_neg,div_eq_mul_inv]
    rw [←f]
    exact Real.exp_lt_exp.mpr (by linarith only [late])
  have R1:r₀<1/(4*v^2):=rsmall.trans_le (min_le_right _ _)
  have S:Real.sqrt (4*r₀)≤1/v:=by
    have a:=lt_of_lt_of_eq (mul_lt_mul_of_pos_left R1 (by norm_num:0<(4:ℝ)))
      (show 4*(1/(4*v^2))=(1/v)^2 by field_simp [vp.ne'] <;> ring)
    exact (Real.sqrt_le_sqrt a.le).trans_eq (Real.sqrt_sq (div_nonneg zero_le_one vp.le))
  have X:∀r,0<x r:=(c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units ε ep).2.2.2.2.2.1
  by_cases z:κ=0
  · have b₀:(1:ℝ)/2*(4*r₀)^(1-(1/2:ℝ))≤1/2:=by
      rw [show (1:ℝ)-1/2=1/2 by norm_num,←Real.sqrt_eq_rpow]
      have v1:1≤v:=le_max_left _ _
      have s1:(1:ℝ)/v≤1:=(div_le_one vp).mpr v1
      linarith only [S.trans s1]
    obtain ⟨u,h,H,even,hg,rim,bd,rad⟩:=c30rTod5_the_same_extreme_rounded_profile_has_its_true_original_power_bound_with_no_loss_at_the_join
      ε r₀ 1 (1/2) B ep er zero_lt_one (by norm_num) (by norm_num) (by simpa only [one_mul] using b₀)
    refine ⟨u,h,H,even,?_,factor ▸ rim,?_,?_⟩
    · simpa only [β,pow,z,if_true,one_mul] using hg
    · intro r hr
      have hr':r∈Icc (ε/4) r₀:=factor.symm ▸ hr
      rw [←factor]
      convert bd r hr' using 1 <;> simp [z] <;> norm_num
    · intro s hs
      have r:=rad s hs
      exact ⟨X s,by simpa only [z,if_true] using ⟨r.1,r.2.1⟩,r.2.2⟩
  · have sκ:κ*Real.sqrt (4*r₀)≤1:=calc
      _≤v*Real.sqrt (4*r₀):=mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
      _≤v*(1/v):=mul_le_mul_of_nonneg_left S vp.le
      _=1:=by field_simp [vp.ne']
    have P:κ*1*(1/2:ℝ)*(4*r₀)^(1/2:ℝ)≤1/2:=by
      rw [←Real.sqrt_eq_rpow]
      nlinarith only [sκ]
    obtain ⟨u,h,H,even,hg,rim,bd,rad⟩:=c30rTod5_the_same_nondegenerate_rounded_profile_has_its_true_uniform_upper_bound
      ε r₀ κ 1 (1/2) B ep er (lt_of_le_of_ne kp (Ne.symm z)) zero_lt_one (by norm_num) P
    refine ⟨u,h,H,even,?_,factor ▸ rim,?_,?_⟩
    · simpa only [β,pow,z,if_false,one_mul] using hg
    · intro r hr
      have hr':r∈Icc (ε/4) r₀:=factor.symm ▸ hr
      rw [←factor]
      convert bd r hr' using 1 <;> simp [z] <;> norm_num
    · intro s hs
      have r:=rad s hs
      exact ⟨X s,by simpa only [z,if_false] using ⟨r.1,r.2.1⟩,r.2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_original_reference_sphere_in_the_same_log_end_pays_both_rounded_power_profiles_for_all_later_cuts
