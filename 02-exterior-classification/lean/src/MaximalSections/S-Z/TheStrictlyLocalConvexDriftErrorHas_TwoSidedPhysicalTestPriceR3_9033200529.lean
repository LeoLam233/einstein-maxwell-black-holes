import C30RTod5TheTrueCompactAngularStokesPartitionPatchesOnePhysicalDivergenceAndItsExactPairingWithEveryGlobalSmoothScalarR2
import C30RTod5ConvexAbsoluteRegularizationOfTheSameAngularSolutionHasOnlyTheTrueBoundedZerothOrderDriftError
import C30RTod5TheOneActualAngularConservationIntegralTurnsTheConvexDriftLowerErrorIntoAnAbsoluteWeakPriceR3

namespace EMClassification.Tod4
open C30RSeatEnds Tod3.Recovery Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E₂)
local notation "∂₀" => c30rTod5EuclideanAngularDerivative

variable {Y:Type*}[TopologicalSpace Y][T2Space Y][CompactSpace Y][MeasurableSpace Y][BorelSpace Y]
 [ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

theorem c30rTod5_the_positive_angular_absolute_regularizer_is_smooth_for_every_positive_epsilon
    (ε:ℝ)(ep:0<ε):ContDiff ℝ ∞ (c30rTod5AngularAbsRegularization ε):=by
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt
    (fun x=>ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos ep)))

/-- On the unchanged physical compact measured carrier, the local convexity
inequality becomes a genuine two-sided error estimate. The sharp local
coefficient only needs to be bounded on each true partition support. -/
theorem c30rTod5_the_same_regularized_angular_current_has_a_two_sided_weak_error_with_one_true_compact_area
    {I:Type*}[Fintype I]
    (A:ActualOriginalAngleMetricAtlas Y)(μ:Measure Y)[IsFiniteMeasure μ]
    (read:∀i,μ.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source)
    (fw:∀i,ContMDiffOn I₂ IE ∞ (A.chart i) (A.chart i).source)
    (bw:∀i,ContMDiffOn IE I₂ ∞ (A.chart i).symm (A.chart i).target)
    (rho:∀i z,z∈(A.chart i).target→0<A.realDensity i z)
    (rhoC:∀i,ContinuousOn (A.realDensity i) (A.chart i).target)
    (i:I→Y)(χ:I→Y→ℝ)(χs:∀k,ContMDiff I₂ I₁ ∞ (χ k))
    (χsub:∀k,tsupport (χ k)⊆(A.chart (i k)).source)(χp:∀k x,0≤χ k x)
    (one:∀x,∑k,χ k x=1)
    (a:I→Fin 2→Fin 2→E₂→ℝ)(b:I→Fin 2→E₂→ℝ)
    (as:∀k l j,ContDiffOn ℝ ∞ (a k l j) (A.chart (i k)).target)
    (bs:∀k l,ContDiffOn ℝ ∞ (b k l) (A.chart (i k)).target)
    (ps:∀k z,z∈(A.chart (i k)).target→∀v:Fin 2→ℝ,0≤∑l,∑j,a k l j z*v l*v j)
    (u:Y→ℝ)(us:ContMDiff I₂ I₁ ∞ u)
    (pde:∀k z,z∈(A.chart (i k)).target→
      c30rTod5ActualAngularNativeDivergenceOperator (a k) (b k) (u∘(A.chart (i k)).symm) z=0)
    (X:∀ε:ℝ,0<ε→∀x:Y,TangentSpace I₂ x)
    (pc:∀ε (ep:0<ε) (ψ:Y→ℝ),ContMDiff I₂ I₁ ∞ ψ→
        Continuous (fun x=>(show ℝ from mfderiv I₂ I₁ ψ x (X ε ep x))))
    (frame:∀ε (ep:0<ε) k x,x∈(A.chart (i k)).source→
      let g:=c30rTod5AngularAbsRegularization ε∘u∘(A.chart (i k)).symm
      let J:=fun (l:Fin 2)(z:E₂)=>(∑j:Fin 2,a k l j z*∂₀ j g z)+b k l z*g z
      (∑l:Fin 2,J l (A.chart (i k) x) • knActualAngularAxis l)=
        A.realDensity (i k) (A.chart (i k) x) • (mfderiv I₂ IE (A.chart (i k)) x) (X ε ep x)):
    ∃ M≥0,∀ε (ep:0<ε) (ψ:Y→ℝ),ContMDiff I₂ I₁ ∞ ψ→∀K≥0,(∀x,|ψ x|≤K)→
      |∫x,(show ℝ from mfderiv I₂ I₁ ψ x (X ε ep x)) ∂μ|≤ε*(K*(μ.real univ*(2*M))) := by
  classical
  let e(k:I):=A.chart (i k)
  let V(k:I)(z:E₂):ℝ:=|∑l:Fin 2,∂₀ l (b k l) z|/A.realDensity (i k) z
  have vc(k:I):ContinuousOn (V k) (e k).target:=by
    have row(l:Fin 2):ContDiffOn ℝ ∞ (∂₀ l (b k l)) (e k).target:=
      ((bs k l).fderiv_of_isOpen (e k).open_target (by simp)).clm_apply contDiffOn_const
    exact ((continuousOn_finset_sum _ (fun l _=>(row l).continuousOn)).abs).div (rhoC _) (fun z Z=>(rho _ z Z).ne')
  have ts(k:I):IsCompact (tsupport (χ k)):=isClosed_closure.isCompact
  have wC(k:I):ContinuousOn (V k∘e k) (tsupport (χ k)):=
    (vc k).comp ((e k).continuousOn.mono (χsub k)) (fun x X=>(e k).map_source (χsub k X))
  choose L Lb using fun k=>(ts k).exists_bound_of_continuousOn (wC k)
  let M:ℝ:=∑k:I,max 0 (L k)
  have Mp:0≤M:=Finset.sum_nonneg (fun _ _=>le_max_left _ _)
  refine ⟨M,Mp,?_⟩
  intro ε ep ψ ψs K Kp Kb
  let uε:=c30rTod5AngularAbsRegularization ε∘u
  have SO(c:Y→ℝ)(cs:ContMDiff I₂ I₁ ∞ c)(k:I):
      ContDiffOn ℝ ∞ (c∘(e k).symm) (e k).target:=by
    intro z Z
    exact (contMDiffAt_iff_contDiffAt.mp ((cs _).comp z
      ((bw (i k)).contMDiffAt ((e k).open_target.mem_nhds Z)))).contDiffWithinAt
  have vS:ContMDiff I₂ I₁ ∞ uε:=
    ((c30rTod5_the_positive_angular_absolute_regularizer_is_smooth_for_every_positive_epsilon ε ep).contMDiff).comp us
  let g(k:I):=uε∘(e k).symm
  let J(k:I)(l:Fin 2)(z:E₂):ℝ:=(∑j:Fin 2,a k l j z*∂₀ j (g k) z)+b k l z*g k z
  let D(k:I)(z:E₂):ℝ:=c30rTod5ActualAngularNativeDivergenceOperator (a k) (b k) (g k) z
  let E(k:I)(x:Y):ℝ:=D k (e k x)/A.realDensity (i k) (e k x)
  have js(k:I)(l:Fin 2):ContDiffOn ℝ ∞ (J k l) (e k).target:=
    (ContDiffOn.sum fun j _=>(as k l j).mul (((SO uε vS k).fderiv_of_isOpen (e k).open_target (by simp)).clm_apply
      contDiffOn_const)).add ((bs k l).mul (SO uε vS k))
  have dc(k:I):ContinuousOn (D k) (e k).target:=by
    have row(l:Fin 2):ContDiffOn ℝ ∞ (∂₀ l (J k l)) (e k).target:=
      ((js k l).fderiv_of_isOpen (e k).open_target (by simp)).clm_apply contDiffOn_const
    exact continuousOn_finset_sum _ (fun l _=>(row l).continuousOn)
  have ec(k:I):ContinuousOn (E k) (e k).source:=
    ((dc k).div (rhoC (i k)) (fun z Z=>(rho _ z Z).ne')).comp (e k).continuousOn
      (fun x X=>(e k).map_source X)
  have payDiv(k:I)(z:E₂)(Z:z∈(e k).target):
      (∑l:Fin 2,fderiv ℝ (J k l) z (knActualAngularAxis l))=A.realDensity (i k) z*E k ((e k).symm z):=by
    change D k z=A.realDensity (i k) z*(D k (e k ((e k).symm z))/A.realDensity (i k) (e k ((e k).symm z)))
    rw [(e k).right_inv Z]
    field_simp [(rho _ _ Z).ne']
  obtain ⟨FC,zero,pair⟩:=
    c30rTod5_the_one_compact_physical_angular_current_has_exact_global_test_pairings_by_its_original_local_divergences
      A μ read fw bw i χ χs χsub one (X ε ep) (pc ε ep) knActualAngularAxis J E
      (fun k l=>(js k l).of_le (by simp)) ec (frame ε ep) payDiv
  let G:=fun x=>∑k,χ k x*E k x
  have low(k:I)(x:Y):(-ε)*(max 0 (L k))*(χ k x)≤χ k x*E k x:=by
    by_cases T:x∈tsupport (χ k)
    · have v:=χsub k T
      have Z: e k x∈(e k).target:=(e k).map_source v
      have q₀ := c30rTod5_the_same_signed_angular_solution_under_convex_absolute_regularization_pays_its_exact_one_sided_drift_error
       (e k).target (e k).open_target (a k) (b k) (as k) (bs k) (u∘(e k).symm)
       (SO u us k) (e k x) Z (ps k _ Z) (pde k _ Z) ε ep
      have lr:(-ε)*V k (e k x)≤E k x:=by
        change (-ε)*(|∑l:Fin 2,∂₀ l (b k l) (e k x)|/A.realDensity (i k) (e k x))≤
          D k (e k x)/A.realDensity (i k) (e k x)
        rw [←mul_div_assoc]
        exact div_le_div_of_nonneg_right q₀ (rho _ _ Z).le
      have vb:V k (e k x)≤max 0 (L k):=
        (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs,Function.comp_apply] using Lb k x T : |V k (e k x)|≤L k).trans
          (le_max_right _ _))
      have p₀:=mul_le_mul_of_nonpos_left vb (neg_nonpos.mpr ep.le)
      rw [mul_comm (χ k x) (E k x)]
      exact mul_le_mul_of_nonneg_right (p₀.trans lr) (χp k x)
    · simp [image_eq_zero_of_notMem_tsupport T]
  have χle(k:I)(x:Y):χ k x≤1:=by
    rw [←one x]
    exact Finset.single_le_sum (f:=fun j=>χ j x) (fun j _=>χp j x) (Finset.mem_univ k)
  have lower(x:Y):-(ε*M)≤G x:=by
    rw [←neg_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h₀:(-ε)*max 0 (L k)≤0:=mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ep.le) (le_max_left _ _)
    have h₁:=mul_le_mul_of_nonpos_left (χle k x) h₀
    rw [mul_one] at h₁
    exact h₁.trans (low k x)
  have Ki:Integrable (fun x=>ψ x*G x) μ:=
    (ψs.continuous.mul FC).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have Gi:Integrable G μ:=FC.integrable_of_hasCompactSupport isClosed_closure.isCompact
  have P:=c30rTod5_a_true_zero_mean_angular_divergence_with_lower_error_has_a_two_sided_weighted_weak_price
    μ G ψ (ε*M) K (mul_nonneg ep.le Mp) Kp Gi Ki (Eventually.of_forall lower) (Eventually.of_forall Kb) zero
  rw [pair ψ ψs,abs_neg] at P
  exact P.trans_eq (by ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_positive_angular_absolute_regularizer_is_smooth_for_every_positive_epsilon
#print axioms EMClassification.Tod4.c30rTod5_the_same_regularized_angular_current_has_a_two_sided_weak_error_with_one_true_compact_area