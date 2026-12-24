import TOD6_OTHER_END_ACTUAL_THE_GLOBALLY_SINGLE_VALUED_INVERSE_OF_THE_ACTUAL_AFFINE_CLOCK_IS_C2_NEAR_EVERY_REAL_ORIGINAL_TIME_AND_HAS_THE_RECIPROCAL_PHYSICAL_DERIVATIVE_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_INFINITE_TUBE_IMPOSSIBLE_R4
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {B:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

def actualAffineOriginalParameterReconstruction (κ:ℝ→ℝ) (z:(ℝ×B)×ℝ):ℝ×(B×ℝ):=
  let s:=Function.invFun (horizonGeneratorAffineClock κ) z.1.1
  (s,(z.1.2,horizonGeneratorAffineFactor κ s*z.2))

theorem the_true_infinite_affine_reconstruction_has_one_global_left_inverse_and_local_right_inverse_with_actual_height_derivative
    (κ:ℝ→ℝ) (hκ:ContDiff ℝ 1 κ):
    let A:=horizonActualInfiniteAffineMap (B:=B) κ
    let J:=actualAffineOriginalParameterReconstruction (B:=B) κ
    (∀ q:ℝ×(B×ℝ),J (A q)=q) ∧ ∀ q:ℝ×(B×ℝ),ContDiffAt ℝ (1+1) J (A q) ∧
      (∀ᶠ z in 𝓝 (A q),A (J z)=z) ∧
      fderiv ℝ J (A q) (0,1)=(0,(0,horizonGeneratorAffineFactor κ q.1)):=by
  classical
  let P:=horizonGeneratorAffineFactor κ
  let Φ:=horizonGeneratorAffineClock κ
  let ψ:=Function.invFun Φ
  let A:=horizonActualInfiniteAffineMap (B:=B) κ
  let J:=actualAffineOriginalParameterReconstruction (B:=B) κ
  obtain ⟨li,hψ⟩:=actual_global_inverse_of_the_true_affine_clock_is_local_C2_with_the_reciprocal_real_orbit_derivative κ hκ
  change (∀ s:ℝ,ψ (Φ s)=s) at li
  have hP:ContDiff ℝ (1+1) P:=(actual_original_C1_nonaffinity_makes_its_own_affine_factor_and_integrated_time_twice_continuously_differentiable κ hκ).1
  have hp(s:ℝ):P s≠0:=(horizon_generator_affine_factor_positive κ s).ne'
  refine ⟨?_,?_⟩
  · intro q
    change (ψ (Φ q.1),(q.2.1,P (ψ (Φ q.1))*(q.2.2/P q.1)))=q
    rw [li]
    exact Prod.ext rfl (Prod.ext rfl (by field_simp [hp]))
  · intro q
    let z:=A q
    let S:=fun v:(ℝ×B)×ℝ=>ψ v.1.1
    have hs:ContDiffAt ℝ (1+1) S z:=(hψ q.1).1.comp z (contDiffAt_fst.fst)
    have hJ:ContDiffAt ℝ (1+1) J z:=hs.prodMk (contDiffAt_fst.snd.prodMk ((hP.contDiffAt.comp z hs).mul contDiffAt_snd))
    refine ⟨hJ,?_,?_⟩
    · have hz:Tendsto (fun v:(ℝ×B)×ℝ=>v.1.1) (𝓝 z) (𝓝 (Φ q.1)):=continuousAt_fst.fst.tendsto
      have hBack:∀ᶠ t in 𝓝 (Φ q.1),Φ (ψ t)=t:=(hψ q.1).2.1
      have ht:∀ᶠ v in 𝓝 z,Φ (ψ v.1.1)=v.1.1:=hz.eventually hBack
      filter_upwards [ht] with v hv
      change ((Φ (ψ v.1.1),v.1.2),P (ψ v.1.1)*v.2/P (ψ v.1.1))=v
      exact Prod.ext (Prod.ext hv rfl) (by field_simp [hp])
    · let line:=fun r:ℝ=>(z.1,z.2+r)
      have du:HasDerivAt (fun r:ℝ=>z.2+r) 1 0:=(hasDerivAt_id (0:ℝ)).const_add z.2
      have dl:HasDerivAt line (0,1) 0:=(hasDerivAt_const _ _).prodMk du
      have l0:line 0=z:=by simp [line]
      have dJ':HasFDerivAt J (fderiv ℝ J z) (line 0):=l0.symm ▸ (hJ.differentiableAt (by norm_num)).hasFDerivAt
      have rr:=dJ'.comp_hasDerivAt (0:ℝ) dl
      have eq: J ∘ line = fun r:ℝ => (q.1,(q.2.1,P q.1*(z.2+r))):=by
        funext r
        change (ψ (Φ q.1),(q.2.1,P (ψ (Φ q.1))*(z.2+r)))=_
        rw [li]
      have dc:HasDerivAt (fun _:ℝ=>P q.1) 0 0:=hasDerivAt_const _ _
      have dh0:HasDerivAt (fun r:ℝ=>P q.1*(z.2+r)) (0*(z.2+0)+P q.1*1) 0:=dc.mul du
      have dh:HasDerivAt (fun r:ℝ=>P q.1*(z.2+r)) (P q.1) 0:=by simpa only [zero_mul,mul_one,zero_add] using dh0
      have df:HasDerivAt (fun r:ℝ=>(q.1,(q.2.1,P q.1*(z.2+r)))) (0,(0,P q.1)) 0:=
        (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk dh)
      exact rr.unique (eq.symm ▸ df)
end
end EMClassification
#print axioms EMClassification.the_true_infinite_affine_reconstruction_has_one_global_left_inverse_and_local_right_inverse_with_actual_height_derivative
