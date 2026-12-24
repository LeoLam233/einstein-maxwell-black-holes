import TOD2_REALIZATION_MP_ACTUAL_BUNDLED_SIGNED_FIELDS_ON_TRUE_PRODUCT_R4
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_NATIVE_ANALYTIC_ALL_ROWS_R10
import TOD2_REALIZATION_ACTUAL_CHART_SMOOTH_SCALAR_AND_DIFFERENTIAL_R2

/-! Smoothness of the true signed collar fields, in every original
ambient chart and at both axes, is obtained from the same five
physical observation functions and the analytic coefficient words. -/
namespace EMClassification.MPCenters
open Set Function Filter TopologicalSpace KNConverse
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
local notation "W" => KNModelVelocity
variable {k:ℕ}

theorem mp_actual_signed_both_formula_fields_contDiffAt_with_actual_moving_columns
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (x:E) (q:E→ℝ×Spatial)
    (u v:E→W) (qS:ContDiffAt ℝ ∞ q x) (uS:ContDiffAt ℝ ∞ u x) (vS:ContDiffAt ℝ ∞ v x)
    (n:P.mpSignedCollarDenominator i (q x)≠0)
    (s:∀j:Fin k,j≠i→P.actualMPBlowupPosition i (q x).1 (q x).2≠P.center j) :
    ContDiffAt ℝ ∞ (fun z=>P.mpActualSignedNativeMetric i ε (q z) (u z) (v z)) x ∧
    ContDiffAt ℝ ∞ (fun z=>P.mpActualSignedNativeFaraday i ε (q z) (u z) (v z)) x := by
  let Z:=(ℝ×Spatial)×(W×W)
  let Q : Z→L[ℝ](ℝ×Spatial):=ContinuousLinearMap.fst ℝ _ _
  let U : Z→L[ℝ]W:=(ContinuousLinearMap.fst ℝ W W).comp (ContinuousLinearMap.snd ℝ _ _)
  let V : Z→L[ℝ]W:=(ContinuousLinearMap.snd ℝ W W).comp (ContinuousLinearMap.snd ℝ _ _)
  let C:=fun z:E=>(q z,u z,v z)
  have S : ContDiffAt ℝ ∞ C x:=qS.prodMk (uS.prodMk vS)
  have A:=P.mp_actual_signed_native_metric_and_Faraday_analytic_along_same_moving_columns
    i ε (C x) Q U V (Q.analyticAt _) (U.analyticAt _) (V.analyticAt _) n s
  exact ⟨A.1.contDiffAt.comp x S,A.2.contDiffAt.comp x S⟩

theorem mp_actual_signed_same_true_product_fields_smooth
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (U:Opens ℝ)
    [ChartedSpace E (KNTrueOpenProduct U)] [IsManifold STModel ∞ (KNTrueOpenProduct U)]
    (c:∀j:Fin 5,ContMDiff STModel RModel ∞ (knGenuineProductObservations U j))
    (H:∀r:U,∀n:KNUnitDirection,
      P.mpSignedCollarDenominator i (r.val,n.val)≠0 ∧
      ∀j:Fin k,j≠i→P.actualMPBlowupPosition i r.val n.val≠P.center j) :
    SmoothTwoTensor (mpActualSignedProductMetric U P i ε) ∧
    SmoothTwoTensor (mpActualSignedProductFaraday U P i ε) := by
  have Q (p:KNTrueOpenProduct U) (w v:E) :
      ∃ g f:E→ℝ,ContDiffOn ℝ ∞ g (extChartAt STModel p).target ∧
        ContDiffOn ℝ ∞ f (extChartAt STModel p).target ∧
        let e:=extChartAt STModel p
        EqOn (fun z=>mpActualSignedProductMetric U P i ε (e.symm z)
          (mfderiv STModel STModel e.symm z w) (mfderiv STModel STModel e.symm z v)) g e.target ∧
        EqOn (fun z=>mpActualSignedProductFaraday U P i ε (e.symm z)
          (mfderiv STModel STModel e.symm z w) (mfderiv STModel STModel e.symm z v)) f e.target := by
    let e:=extChartAt STModel p
    let J:=knGenuineProductObservations U
    let a:=fun j:Fin 5=>J j∘e.symm
    let L:=fun (w:E) (z:E) (j:Fin 5)=>fderiv ℝ (a j) z w
    let r:=fun z:E=>(a 1 z,fun j:Ix3=>a j.succ.succ z)
    let W₁:=fun z:E=>((L w z 0,L w z 1),fun j:Ix3=>L w z j.succ.succ)
    let W₂:=fun z:E=>((L v z 0,L v z 1),fun j:Ix3=>L v z j.succ.succ)
    let g:=fun z=>P.mpActualSignedNativeMetric i ε (r z) (W₁ z) (W₂ z)
    let F:=fun z=>P.mpActualSignedNativeFaraday i ε (r z) (W₁ z) (W₂ z)
    have A (j:Fin 5) (z:E) (t:E) (Z:z∈e.target) :=
      actual_native_scalar_observable_and_directional_derivative_in_chart (J j) (c j) p z t Z
    have D (z:E) (t:E) (Z:z∈e.target) :
        ContDiffAt ℝ ∞ (fun x=>((L t x 0,L t x 1),fun j:Ix3=>L t x j.succ.succ)) z :=
      ((A 0 z t Z).2.1.prodMk (A 1 z t Z).2.1).prodMk
        (contDiffAt_pi.mpr fun j=>(A j.succ.succ z t Z).2.1)
    have S (z:E) (Z:z∈e.target) : ContDiffAt ℝ ∞ g z∧ContDiffAt ℝ ∞ F z := by
      have rS : ContDiffAt ℝ ∞ r z :=
        (A 1 z w Z).1.prodMk (contDiffAt_pi.mpr fun j=>(A j.succ.succ z w Z).1)
      obtain ⟨n,s⟩:=H (e.symm z).2.1 (e.symm z).2.2
      exact P.mp_actual_signed_both_formula_fields_contDiffAt_with_actual_moving_columns
          i ε z r W₁ W₂ rS (D z w Z) (D z v Z) n s
    have B (z:E) (Z:z∈e.target) (u:E) :
        knActualNativeOpenVelocity U (e.symm z) (mfderiv STModel STModel e.symm z u)=
          ((L u z 0,L u z 1),fun j:Ix3=>L u z j.succ.succ) :=
      Prod.ext (Prod.ext (A 0 z u Z).2.2.symm (A 1 z u Z).2.2.symm)
        (funext fun j=>(A j.succ.succ z u Z).2.2.symm)
    refine ⟨g,F,fun z Z=>(S z Z).1.contDiffWithinAt,fun z Z=>(S z Z).2.contDiffWithinAt,?_,?_⟩
    · intro z Z
      change mpActualSignedProductMetric U P i ε (e.symm z)
        (mfderiv STModel STModel e.symm z w) (mfderiv STModel STModel e.symm z v)=_
      rw [(mp_actual_signed_product_two_fields_are_same_true_tangent_words U P i ε (e.symm z) _ _).1,
        B z Z w,B z Z v]
      rfl
    · intro z Z
      change mpActualSignedProductFaraday U P i ε (e.symm z)
        (mfderiv STModel STModel e.symm z w) (mfderiv STModel STModel e.symm z v)=_
      rw [(mp_actual_signed_product_two_fields_are_same_true_tangent_words U P i ε (e.symm z) _ _).2,
        B z Z w,B z Z v]
      rfl
  constructor
  · intro p e w v
    obtain ⟨g,_,gS,_,G,_⟩:=Q p w v
    exact gS.congr G
  · intro p e w v
    obtain ⟨_,F,_,FS,_,B⟩:=Q p w v
    exact FS.congr B

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_signed_both_formula_fields_contDiffAt_with_actual_moving_columns
#print axioms EMClassification.MPCenters.mp_actual_signed_same_true_product_fields_smooth
