import C30RSeatEndsThePhysicalStationaryTranslationOfOneActualNormalFibreIsUnaffectedByChangingItsOriginalSourceAndReceivingLocalReadersR2
import C30RSeatEndsTheActualObserverNormalizedNormalExponentialOfOneCompactMaterialCornerBodyHasAUniformSignedSquareOfPhysicalFourDimensionalLocalInversesR3
open Set Filter Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section
local notation "Ω" => (ℝ×ℝ)

/-- The old quadrant may have several angle labels over the same spacetime point.
Fix just one receiving physical foot and one actual local inverse of its signed
normal exponential. Two stationary gains on this fibre are literally equal:
apply the inverse to a single sufficiently small positive diagonal point. -/
theorem two_positive_stationary_normal_gains_on_the_same_original_fibre_agree_if_the_recipient_has_its_genuine_signed_physical_normal_inverse
    {C M X:Type*}[TopologicalSpace X][TopologicalSpace M]
    (motion:ℝ→M→M)(P:ℝ→C→C)(f:Ω×C→M)(s:ℝ)(y:C)(a b:ℝ)(ha:0<a)(hb:0<b)
    (h₁:sameStationaryNormalFibre motion P f s y a)(h₂:sameStationaryNormalFibre motion P f s y b)
    (m:X)(J:ℝ×ℝ×X→M)(inv:MaterialRoomAt J (0,0,m))
    (read:∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→f (n,P s y)=J (n.1,n.2,m)):a=b:=by
  obtain ⟨e,me,germ⟩:=inv
  let diag:=fun r:ℝ=>(r,r)
  have td:Tendsto diag (𝓝 0) (𝓝 (0:Ω)):=tendsto_id.prodMk_nhds tendsto_id
  let d:=fun (k r:ℝ)=>(k*r,r/k)
  let u:=fun (k r:ℝ)=>(k*r,r/k,m)
  have dt(k:ℝ):Tendsto (d k) (𝓝 0) (𝓝 (0:Ω)):=by
    have co:Continuous (d k):=(continuous_const.mul continuous_id).prodMk (continuous_id.div_const k)
    change Tendsto (d k) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ),(0:ℝ)))
    simpa only [d,mul_zero,zero_div] using co.continuousAt.tendsto (x:=(0:ℝ))
  have ut(k:ℝ):Tendsto (u k) (𝓝 0) (𝓝 (0,0,m)):=by
    have co:Continuous (u k):=(continuous_const.mul continuous_id).prodMk ((continuous_id.div_const k).prodMk continuous_const)
    simpa only [u,mul_zero,zero_div] using co.continuousAt.tendsto (x:=(0:ℝ))
  have eff(k:ℝ)(hk:0<k)(hh:sameStationaryNormalFibre motion P f s y k):
      ∀ᶠ r:ℝ in 𝓝 0,0<r→u k r∈e.source ∧ motion s (f (diag r,y))=e (u k r):=by
    filter_upwards [td.eventually hh,(dt k).eventually read,(ut k).eventually germ,
      (ut k).eventually (e.open_source.mem_nhds me)] with r hl hr ej es
    intro pos
    refine ⟨es,?_⟩
    exact (hl pos pos).trans ((hr (mul_pos hk pos) (div_pos pos hk)).trans ej)
  have both:∀ᶠ r:ℝ in 𝓝[>] 0,0<r ∧
        (u a r∈e.source ∧ motion s (f (diag r,y))=e (u a r)) ∧
        (u b r∈e.source ∧ motion s (f (diag r,y))=e (u b r)):=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (eff a ha h₁),
      mem_nhdsWithin_of_mem_nhds (eff b hb h₂)] with r pos ax bx
    exact ⟨pos,ax pos,bx pos⟩
  obtain ⟨r,rp,⟨sa,ea⟩,sb,eb⟩:=both.exists
  have eq:=e.injOn sa sb (ea.symm.trans eb)
  have scalar:a*r=b*r:=congrArg Prod.fst eq
  exact mul_right_cancel₀ rp.ne' scalar
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.two_positive_stationary_normal_gains_on_the_same_original_fibre_agree_if_the_recipient_has_its_genuine_signed_physical_normal_inverse
