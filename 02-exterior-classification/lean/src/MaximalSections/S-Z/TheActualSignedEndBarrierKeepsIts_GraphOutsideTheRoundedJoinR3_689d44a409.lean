import C30RTod5TheActualRoundedModelJoinsItsTruePowerCurrentThroughOneStrictSignedSmoothTaperR3
import C30RTod5TheActualSignedModelCurrentProducesOneEvenSmoothSpacelikeBarrierHeightAtItsOriginalRim

namespace EMClassification.Tod4
open Set Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem c30rTod5_the_true_signed_radial_current_inverse_recovers_the_existing_spacelike_power_slope
    (a d s : ℝ) (a₀ : 0<a) (P : 0<1-d*s^2) :
    c30rTod5RoundedSlopeOfSignedRadialCurrent a d (a*s/Real.sqrt (1-d*s^2))=s := by
  let D := 1-d*s^2
  let S := Real.sqrt D
  let q := a*s/S
  have Ds : S^2=D := Real.sq_sqrt P.le
  have S₀ : 0<S := Real.sqrt_pos.2 P
  have Z : a^2+d*q^2=a^2/D := by
    rw [show q^2=a^2*s^2/D by dsimp only [q];rw [div_pow,mul_pow,Ds]]
    field_simp [show D≠0 from P.ne']
    dsimp only [D]
    ring
  change q/Real.sqrt (a^2+d*q^2)=s
  rw [Z,Real.sqrt_div (sq_nonneg a),Real.sqrt_sq a₀.le]
  change (a*s/S)/(a/S)=s
  field_simp [a₀.ne',S₀.ne']

/-- A single actual signed model barrier, even at the real join, is
produced by strictly tapering its power current and integrating the
actual spacelike inverse. On the retained outer part it is *the same*
original power height, not a second comparison shifted at the taper.
The available radial scale budget bounds the extra height only on the
closed last cap. -/
theorem c30rTod5_the_actual_end_power_barrier_extends_across_its_signed_join_without_changing_its_real_outer_height
    (R u v ref cap : ℝ) (u₀ : 0<u) (uv : u<v) (vR : v<R)
    (refO : ref∈Ioo v R) (capO : cap∈Ioo v R)
    (a d Q β : ℝ→ℝ)
    (aC : ContDiffOn ℝ ∞ a (Ioo (-R) R)) (dC : ContDiffOn ℝ ∞ d (Ioo (-R) R))
    (QC : ContDiffOn ℝ ∞ Q (Ioo (-R) R))
    (a₀ : ∀ x∈Ioo (-R) R,0<a x) (d₀ : ∀ x∈Ioo (-R) R,0≤d x)
    (ae : ∀ x∈Ioo (-R) R,a (-x)=a x) (de : ∀ x∈Ioo (-R) R,d (-x)=d x)
    (qneg : ∀ x∈Ico (0:ℝ) R,Q x<0) (qdec : ∀ x∈Ico (0:ℝ) R,deriv Q x<0)
    (orig : ∀ x∈Ioo v R, DifferentiableAt ℝ β x ∧
      0<1-d x*(deriv β x)^2 ∧
      Q x=a x*deriv β x/Real.sqrt (1-d x*(deriv β x)^2))
    (A M : ℝ) (A₀ : 0<A)
    (budget : ∀ x∈Icc (0:ℝ) cap,A≤a x ∧ |Q x|≤M) :
    ∃ (q h : ℝ→ℝ),
      ContDiffOn ℝ ∞ h (Ioo (-R) R) ∧
      (∀ x∈Ioo (-R) R,h (-x)=h x) ∧
      (∀ x∈Ioo (-R) R,
        0<1-d x*(deriv h x)^2 ∧
        a x*deriv h x/Real.sqrt (1-d x*(deriv h x)^2)=q x ∧ deriv q x<0) ∧
      EqOn h β (Ioo v R) ∧
      (∀ x∈Icc (0:ℝ) cap,|h x-β cap|≤(M/A)*(cap-x)) := by
  let O := Ioo (-R) R
  let K := Ioo v R
  have R₀ : 0<R := u₀.trans (uv.trans vR)
  have v₀ : 0<v := u₀.trans uv
  have sub : K⊆O := fun _ X=>⟨(neg_lt_zero.mpr R₀).trans (v₀.trans X.1),X.2⟩
  obtain ⟨_,_,q,qC,qo,dd,_,qread,qbd⟩ :=
    c30rTod5_the_true_power_current_has_one_smooth_strictly_decreasing_signed_extension_at_the_actual_join
      R u v u₀ uv vR Q QC qneg qdec
  obtain ⟨h,hC,hr,he,p,osc⟩ :=
    c30rTod5_the_actual_signed_rounded_current_constructs_one_smooth_even_spacelike_height_with_its_original_rim_value
      R ref (β ref) R₀ (sub refO) a d q aC dC qC a₀ d₀ ae de (fun x _=>qo x)
  have sameD (s : ℝ) (S : s∈K) :
      HasDerivAt (fun t=>h t-β t) 0 s := by
    have h1 := (p s (sub S)).1
    obtain ⟨D,P,Qeq⟩ := orig s S
    rw [qread s ⟨S.1.le,S.2⟩,Qeq,
      c30rTod5_the_true_signed_radial_current_inverse_recovers_the_existing_spacelike_power_slope
        (a s) (d s) (deriv β s) (a₀ s (sub S)) P] at h1
    have j : (fun t:ℝ=>h t-β t)=ᶠ[𝓝 s] h-β := Filter.Eventually.of_forall (fun _=>rfl)
    simpa only [sub_self] using ((h1.sub D.hasDerivAt).congr_of_eventuallyEq j)
  have Same : EqOn h β K := by
    intro x X
    let H := fun t=>h t-β t
    have ds (t : ℝ) (T : t∈K) : DifferentiableAt ℝ H t := (sameD t T).differentiableAt
    have norm (t : ℝ) (T : t∈K) : ‖fderiv ℝ H t-(0:ℝ→L[ℝ]ℝ)‖≤0 := by
      have z : ContinuousLinearMap.toSpanSingleton ℝ (0:ℝ)=(0:ℝ→L[ℝ]ℝ) := by
        ext w
        simp
      rw [(sameD t T).hasFDerivAt.fderiv,z,sub_self,norm_zero]
    have y := (convex_Ioo v R).norm_image_sub_le_of_norm_fderiv_le' ds norm refO X
    have y' : ‖H x-H ref‖≤0 := by simpa using y
    have eq := norm_eq_zero.mp (le_antisymm y' (norm_nonneg _))
    change h x-β x-(h ref-β ref)=0 at eq
    linarith only [eq,hr]
  refine ⟨q,h,hC,he,fun x X=>⟨(p x X).2.1,(p x X).2.2,dd x X⟩,Same,?_⟩
  intro x X
  have xO : x∈O := ⟨(neg_lt_zero.mpr R₀).trans_le X.1,X.2.trans_lt capO.2⟩
  have zz (s : ℝ) (S : s∈uIcc cap x) : s∈Icc (0:ℝ) cap := by
    rw [uIcc_comm,uIcc_of_le X.2] at S
    exact ⟨X.1.trans S.1,S.2⟩
  have cost := osc cap (sub capO) x xO A M A₀ (fun s S=>by
    have T := zz s S
    exact ⟨(budget s T).1,(qbd s ⟨T.1,T.2.trans_lt capO.2⟩).trans (budget s T).2⟩)
  simpa only [Same capO,abs_sub_comm x cap,abs_of_nonneg (sub_nonneg.mpr X.2)] using cost

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_signed_radial_current_inverse_recovers_the_existing_spacelike_power_slope
#print axioms EMClassification.Tod4.c30rTod5_the_actual_end_power_barrier_extends_across_its_signed_join_without_changing_its_real_outer_height