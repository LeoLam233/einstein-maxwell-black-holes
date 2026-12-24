import C30RSeatEndsTheActualAngularMassCurrentActingOnOneSmoothCompactPhysicalTestPaysItsOwnDerivativeAndDivergenceInTheUnchangedVolumeR4

namespace EMClassification.Tod4
open C30RSeatEnds Set Filter Function MeasureTheory Topology
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)
local notation "IE" => 𝓘(ℝ,LabelPlane)
local notation "I₁" => 𝓘(ℝ,ℝ)

variable {Y:Type*}[TopologicalSpace Y][T2Space Y][CompactSpace Y][MeasurableSpace Y][BorelSpace Y]
 [ChartedSpace (ℝ×ℝ) Y][IsManifold I₂ ∞ Y]

private theorem realCompactAngularDerivativeSum {I:Type*}(F:Finset I)(w:I→Y→ℝ)
    (x:Y)(ws:∀i,ContMDiff I₂ I₁ ∞ (w i)):
    HasMFDerivAt I₂ I₁ (fun y:Y=>∑i∈F,w i y) x
      (∑i∈F,(show TangentSpace I₂ x→L[ℝ]ℝ from mfderiv I₂ I₁ (w i) x)) := by
  classical
  let D:I→(TangentSpace I₂ x→L[ℝ]ℝ):=fun i=>mfderiv I₂ I₁ (w i) x
  change HasMFDerivAt I₂ I₁ (fun y:Y=>∑i∈F,w i y) x (∑i∈F,D i)
  induction F using Finset.induction_on with
  | empty=>
    have eq:(fun y:Y=>∑i∈(∅:Finset I),w i y)=fun _=>0:=funext (fun _=>Finset.sum_empty)
    rw [eq,Finset.sum_empty]
    exact hasMFDerivAt_const (I:=I₂) (I':=I₁) (0:ℝ) x
  | @insert i F ni ih=>
    have eq:(fun y:Y=>∑j∈insert i F,w j y)=w i+(fun y:Y=>∑j∈F,w j y):=funext (fun _=>Finset.sum_insert ni)
    rw [eq,Finset.sum_insert ni]
    exact (((ws i x).mdifferentiableAt (by simp)).hasMFDerivAt.add ih)

/-- For one actual physical tangent current, the true compact test
identities patch linearly on the original area. No pre-glued scalar
divergence and no independent weak test measure are assumed. -/
theorem c30rTod5_the_one_compact_physical_angular_current_has_exact_global_test_pairings_by_its_original_local_divergences
    {I:Type*}[Fintype I]
    (A:ActualOriginalAngleMetricAtlas Y)(μ:Measure Y)[IsFiniteMeasure μ]
    (read:∀i,μ.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source)
    (fw:∀i,ContMDiffOn I₂ IE ∞ (A.chart i) (A.chart i).source)
    (bw:∀i,ContMDiffOn IE I₂ ∞ (A.chart i).symm (A.chart i).target)
    (i:I→Y)(χ:I→Y→ℝ)(χs:∀k,ContMDiff I₂ I₁ ∞ (χ k))
    (χsub:∀k,tsupport (χ k)⊆(A.chart (i k)).source)(one:∀x,∑k,χ k x=1)
    (X:∀x:Y,TangentSpace I₂ x)
    (pc:∀ψ:Y→ℝ,ContMDiff I₂ I₁ ∞ ψ→Continuous (fun x=>(show ℝ from mfderiv I₂ I₁ ψ x (X x))))
    (α:Fin 2→LabelPlane)(J:I→Fin 2→LabelPlane→ℝ)
    (E:I→Y→ℝ)
    (reg:∀k l,ContDiffOn ℝ 1 (J k l) (A.chart (i k)).target)
    (ec:∀k,ContinuousOn (E k) (A.chart (i k)).source)
    (frame:∀k x,x∈(A.chart (i k)).source→(∑l:Fin 2,J k l (A.chart (i k) x) • α l)=
      A.realDensity (i k) (A.chart (i k) x) • (mfderiv I₂ IE (A.chart (i k)) x) (X x))
    (div:∀k z,z∈(A.chart (i k)).target→(∑l:Fin 2,fderiv ℝ (J k l) z (α l))=
      A.realDensity (i k) z*E k ((A.chart (i k)).symm z)):
    let L:=fun x:Y=>∑k,χ k x*E k x
    Continuous L ∧ (∫x,L x ∂μ)=0 ∧
      ∀ψ:Y→ℝ,ContMDiff I₂ I₁ ∞ ψ→
        (∫x,ψ x*L x ∂μ)= -(∫x,(show ℝ from mfderiv I₂ I₁ ψ x (X x)) ∂μ) := by
  classical
  intro L
  let p(k:I)(x:Y):=χ k x*E k x
  have pC(k:I):Continuous (p k):=by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases X:x∈(A.chart (i k)).source
    · exact (χs k).continuous.continuousAt.mul ((ec k).continuousAt ((A.chart (i k)).open_source.mem_nhds X))
    · apply (continuousAt_const (y:=(0:ℝ))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h=>X (χsub k h))] with y H
      change (0:ℝ)=χ k y*E k y
      rw [show χ k y=0 from H,zero_mul]
  have total:Continuous L:=continuous_finset_sum _ (fun i _=>pC i)
  have identity(ψ:Y→ℝ)(ψs:ContMDiff I₂ I₁ ∞ ψ):
       (∫x,ψ x*L x ∂μ)= -(∫x,(show ℝ from mfderiv I₂ I₁ ψ x (X x)) ∂μ):=by
    let w:=fun (k:I)(x:Y)=>χ k x*ψ x
    have ws(k:I):ContMDiff I₂ I₁ ∞ (w k):=(χs k).mul ψs
    have sum(x:Y):∑k,w k x=ψ x:=by rw [show (∑k,w k x)= (∑k,χ k x)*ψ x from (Finset.sum_mul ..).symm,one,one_mul]
    have wc(k:I):HasCompactSupport (w k):=isClosed_closure.isCompact
    have wt(k:I):tsupport (w k)⊆(A.chart (i k)).source:=by
      apply Subset.trans _ (χsub k)
      apply closure_minimal _ isClosed_closure
      intro x h
      apply subset_tsupport
      intro n
      exact h (show w k x=0 by change χ k x*ψ x=0;rw [n,zero_mul])
    let h(k:I)(x:Y):=w k x*E k x+(show ℝ from mfderiv I₂ I₁ (w k) x (X x))
    have t(k:I):Continuous (h k):=by
      have eq:(fun x=>w k x*E k x)=(fun x=>ψ x*p k x):=by
        funext x
        dsimp only [w,p]
        ring
      have H:h k=(fun x=>ψ x*p k x+(show ℝ from mfderiv I₂ I₁ (w k) x (X x))):=by
        funext x
        change w k x*E k x+_=ψ x*p k x+_
        rw [show w k x*E k x=ψ x*p k x from congrFun eq x]
      rw [H]
      exact (ψs.continuous.mul (pC k)).add (pc _ (ws k))
    have I₀(k:I):(∫x,h k x ∂μ)=0:=
      the_original_angular_vector_and_its_actual_local_coordinate_divergence_pay_the_full_compact_test_identity_in_their_own_metric_measure
       A μ read (i k) (w k) (ws k) (wc k) (wt k) (E k) X (t k).measurable α (J k)
       (fw (i k)) (bw (i k)) (reg k) (frame k) (div k)
    have sd(x:Y):(∑k: I,(show ℝ from mfderiv I₂ I₁ (w k) x (X x)))=
       (show ℝ from mfderiv I₂ I₁ ψ x (X x)):=by
      have ds:=(realCompactAngularDerivativeSum (Y:=Y) (Finset.univ:Finset I) w x ws).mfderiv
      have E:(fun x:Y=>∑k,w k x)=ψ:=funext sum
      rw [E] at ds
      have hx:=DFunLike.congr_fun ds (X x)
      change (show ℝ from mfderiv I₂ I₁ ψ x (X x))=
        ((∑k:I,(show TangentSpace I₂ x→L[ℝ]ℝ from mfderiv I₂ I₁ (w k) x)) (X x)) at hx
      rw [ContinuousLinearMap.sum_apply] at hx
      exact hx.symm
    have combine(x:Y): (∑k,h k x)=ψ x*L x+(show ℝ from mfderiv I₂ I₁ ψ x (X x)):=by
      dsimp only [h]
      rw [Finset.sum_add_distrib,sd]
      congr 1
      change ∑k,(χ k x*ψ x)*E k x=ψ x*(∑k,χ k x*E k x)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _=>by ring)
    have full:(∫x,ψ x*L x+(show ℝ from mfderiv I₂ I₁ ψ x (X x)) ∂μ)=0:=by
      calc
        _=(∫x,∑k,h k x ∂μ):=integral_congr_ae (Eventually.of_forall (fun x=>(combine x).symm))
        _=∑k,∫x,h k x ∂μ:=integral_finset_sum _ (fun k _=>(t k).integrable_of_hasCompactSupport isClosed_closure.isCompact)
        _=0:=Finset.sum_eq_zero (fun k _=>I₀ k)
    have h₁:Integrable (fun x=>ψ x*L x) μ:=(ψs.continuous.mul total).integrable_of_hasCompactSupport isClosed_closure.isCompact
    have h₂:Integrable (fun x=>(show ℝ from mfderiv I₂ I₁ ψ x (X x))) μ:=
      (pc _ ψs).integrable_of_hasCompactSupport isClosed_closure.isCompact
    have add: (∫x,ψ x*L x+(show ℝ from mfderiv I₂ I₁ ψ x (X x)) ∂μ)=
        (∫x,ψ x*L x ∂μ)+(∫x,(show ℝ from mfderiv I₂ I₁ ψ x (X x)) ∂μ):=integral_add h₁ h₂
    rw [add] at full
    linarith only [full]
  have I₀:(∫x,L x ∂μ)=0:=by
    have h:=identity (fun _=>(1:ℝ)) contMDiff_const
    simpa [mfderiv_const] using h
  exact ⟨total,I₀,identity⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_one_compact_physical_angular_current_has_exact_global_test_pairings_by_its_original_local_divergences