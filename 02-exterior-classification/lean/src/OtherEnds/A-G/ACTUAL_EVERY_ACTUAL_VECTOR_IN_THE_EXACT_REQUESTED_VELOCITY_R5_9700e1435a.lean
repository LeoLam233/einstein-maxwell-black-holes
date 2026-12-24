import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
import DOC_STATIONARY_CLOCK_R2
import Mathlib.Analysis.Calculus.Deriv.Prod
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem on_a_true_smooth_regular_level_every_vector_in_its_differential_kernel_is_realized_by_an_actual_curve_of_the_same_level_with_that_exact_velocity
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f:E→ℝ) (z w k:E)
    (hs:ContDiffAt ℝ ∞ f z) (level:f z=0) (tangent:fderiv ℝ f z w=0) (nz:fderiv ℝ f z k≠0):
    ∃u:ℝ→E,u 0=z ∧ ContDiffAt ℝ ∞ u 0 ∧ HasDerivAt u w 0 ∧ (∀ᶠ t in 𝓝 (0:ℝ),f (u t)=0):=by
  let A:ℝ×ℝ→L[ℝ]E:=(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight w+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight k
  let F:=fun v:ℝ×ℝ=>z+A v
  let G:=f ∘ F
  let L:=fderiv ℝ f z
  have F0:F (0,0)=z:=by change z+A 0=z;rw [map_zero,add_zero]
  have A₂:A (0,1)=k:=by change (0:ℝ) • w+(1:ℝ) • k=k;simp
  have hs₀:ContDiffAt ℝ ∞ f (F (0,0)):=F0.symm ▸ hs
  have fD:HasFDerivAt F A (0,0):=A.hasFDerivAt.const_add z
  have fS:ContDiff ℝ ∞ F:=contDiff_const.add A.contDiff
  have hF:HasFDerivAt G (L.comp A) (0,0):=by
    have sz:HasFDerivAt f L (F (0,0)):=F0.symm ▸ (hs.differentiableAt (by simp)).hasFDerivAt
    exact sz.comp (0,0) fD
  have vert:fderiv ℝ G (0,0) (0,1)≠0:=by rw [hF.fderiv];change L (A (0,1))≠0;rw [A₂];exact nz
  obtain ⟨b,b0,bs,eq⟩:=a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates
    {c:ℝ×ℝ|G c=0} (0:ℝ) 0 G (hs₀.comp _ fS.contDiffAt) (show f (F (0,0))=0 from F0.symm ▸ level) vert (Eventually.of_forall fun _=>Iff.rfl)
  let I:=fun t:ℝ=>(t,b t)
  let u:=F ∘ I
  have i0:I 0=(0,0):=Prod.ext rfl b0
  have u0:u 0=z:=by change F (I 0)=z;rw [i0,F0]
  have IS:ContDiffAt ℝ ∞ I 0:=contDiffAt_id.prodMk bs
  have uS:ContDiffAt ℝ ∞ u 0:=fS.contDiffAt.comp 0 IS
  have It:Tendsto I (𝓝 0) (𝓝 ((0,0):ℝ×ℝ)):=by simpa only [i0] using IS.continuousAt.tendsto
  have inLevel:∀ᶠ t in 𝓝 (0:ℝ),f (u t)=0:=(It.eventually eq).mono (fun t h=>h.mpr rfl)
  let b':=deriv b 0
  have bD:HasDerivAt b b' 0:=(bs.differentiableAt (by simp)).hasDerivAt
  have jD:HasDerivAt I (1,b') 0:=HasDerivAt.prodMk (hasDerivAt_id' (0:ℝ)) bD
  have uD:HasDerivAt u (A (1,b')) 0:=by
    have fd:HasFDerivAt F A (I 0):=i0.symm ▸ fD
    exact fd.comp_hasDerivAt 0 jD
  have fDu:HasDerivAt (f ∘ u) (L (A (1,b'))) 0:=by
    have e:HasFDerivAt f L (u 0):=u0.symm ▸ (hs.differentiableAt (by simp)).hasFDerivAt
    exact e.comp_hasDerivAt 0 uD
  have zero:HasDerivAt (f ∘ u) 0 0:=(hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq inLevel
  have forced:=fDu.unique zero
  have Av:A (1,b')=w+b' • k:=by change (1:ℝ) • w+b' • k=w+b' • k;rw [one_smul]
  have h0:b'=0:=by
    rw [Av,map_add,map_smul] at forced
    change L w+b'*(L k)=0 at forced
    have lw:L w=0:=tangent
    rw [lw,zero_add] at forced;exact (mul_eq_zero.mp forced).resolve_right nz
  have truev:A (1,b')=w:=by rw [Av,h0,zero_smul,add_zero]
  exact ⟨u,u0,uS,truev ▸ uD,inLevel⟩
end
end EMClassification
#print axioms EMClassification.on_a_true_smooth_regular_level_every_vector_in_its_differential_kernel_is_realized_by_an_actual_curve_of_the_same_level_with_that_exact_velocity
