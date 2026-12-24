import integration_tod3.SpinActualTheTrueLinearOriginalNormalFluxAtACompactReflectingSeamGivesGlobalStokesBySmoothInteriorExhaustionWithNoFieldOnTheCopy
import integration_tod3.SpinActualDoublePhysicalHeightBoundary

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_inner_cutoff_product_reads_the_actual_doubled_weak_divergence_and_only_the_true_original_normal_slot
    (d:M→ℝ) (j:M→SpaceModel) (c s:M→ℝ) (cs:restActualSpatialWrittenSmooth A c)
    (ss:restActualSpatialWrittenSmooth A s) (T:ℝ) (x:M):
    actualPiecewiseSwitchedWeightedAt (A:=A) d j (fun x=>(1-actualSpinSmoothTailCutoff T (s x))*c x) x=
      (1-actualSpinSmoothTailCutoff T (s x))*actualPiecewiseSwitchedWeightedAt (A:=A) d j c x-
        actualSpinTailCutoffSlope T (s x)*(c x*actualDoubleSwitchedPairing (A:=A) j s x):=by
  let e:=A.chart x
  let y:=e x
  have yt:y∈e.target:=e.map_source (A.memSource x)
  have dc:DifferentiableAt ℝ (c ∘ e.symm) y:=((cs x y yt).contDiffAt (e.open_target.mem_nhds yt)).differentiableAt (by simp)
  have ds:DifferentiableAt ℝ (s ∘ e.symm) y:=((ss x y yt).contDiffAt (e.open_target.mem_nhds yt)).differentiableAt (by simp)
  have es:e.symm y=x:=e.left_inv (A.memSource x)
  have q:=((hasDerivAt_const (s (e.symm y)) (1:ℝ)).sub (actual_spin_tail_cutoff_slope T (s (e.symm y)))).comp_hasFDerivAt y ds.hasFDerivAt
  let k:=fun z=>1-actualSpinSmoothTailCutoff T (s (e.symm z))
  have R:= (q.mul dc.hasFDerivAt).fderiv
  change _+fderiv ℝ (fun z=>k z*c (e.symm z)) y (j x)=_ * (_+fderiv ℝ (c ∘ e.symm) y (j x))-_*(c x*fderiv ℝ (s ∘ e.symm) y (j x))
  rw [show fderiv ℝ (fun z=>k z*c (e.symm z)) y=_ from R]
  simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply,Pi.sub_apply,es,zero_sub]
  ring

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]

theorem actual_spin_the_C30R_selected_half_genuine_interior_weak_law_extends_across_its_compact_seam_using_the_true_tangent_Maxwell_and_vanishing_switch_slots
    (s:M→ℝ) (sc:Continuous s) (ss:restActualSpatialWrittenSmooth A s) (U:Set M) (ur:U={x|0<s x})
    (d:M→ℝ) (j:M→SpaceModel) (away:∀x∉U,d x=0 ∧ j x=0)
    (interior:∀c:M→ℝ,restActualSpatialWrittenSmooth A c→HasCompactSupport c→tsupport c⊆U→
      (∫x,actualPiecewiseSwitchedWeightedAt (A:=A) d j c x ∂A.volume)=0)
    (localData:∀c:M→ℝ,restActualSpatialWrittenSmooth A c→HasCompactSupport c→
       Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j c) A.volume ∧
       AEStronglyMeasurable (fun x=>c x*actualDoubleSwitchedPairing (A:=A) j s x) A.volume ∧
       ∃g:M→ℝ,Integrable g A.volume ∧ (∀x,0≤g x) ∧ ∀x,0≤s x→s x≤2→|c x*actualDoubleSwitchedPairing (A:=A) j s x|≤g x*s x):
    ActualPhysicalCompactSwitchStokes (A:=A) d j:=by
  intro c cs ck
  obtain ⟨ai,jm,g,gi,g0,trace⟩:=localData c cs ck
  refine ⟨ai,?_⟩
  have az (x:M) (xs:s x≤0):actualPiecewiseSwitchedWeightedAt (A:=A) d j c x=0:=by
    have xU:x∉U:=by rw [ur];exact not_lt.mpr xs
    simp [actualPiecewiseSwitchedWeightedAt,(away x xU).1,(away x xU).2]
  apply actual_spin_the_real_selected_side_linear_normal_flux_lets_smooth_interior_cutoffs_cross_every_compact_seam_without_an_assumed_Stokes_boundary_term A.volume s (actualPiecewiseSwitchedWeightedAt (A:=A) d j c) (fun x=>c x*actualDoubleSwitchedPairing (A:=A) j s x) g ai gi g0 az trace sc.measurable jm
  intro n
  let T:ℝ:=1/((n:ℝ)+1)
  have tp:0<T:=by dsimp [T];positivity
  let f:=fun x=>1-actualSpinSmoothTailCutoff T (s x)
  have fs:restActualSpatialWrittenSmooth A f:=fun p=>contDiffOn_const.sub ((actual_spin_smooth_tail_cutoff_profile T).comp_contDiffOn (ss p))
  have supp:tsupport f⊆U:=by
    have inside:tsupport f⊆{x|T≤s x}:=by
      apply closure_minimal _ (isClosed_le continuous_const sc)
      intro x hx
      by_contra late
      have small:s x≤T:=(lt_of_not_ge (show ¬T≤s x from late)).le
      apply hx
      change 1-actualSpinSmoothTailCutoff T (s x)=0
      rw [(actual_spin_smooth_tail_cutoff_reads _ _ tp).2.2.1 small,sub_self]
    rw [ur]
    exact fun x hx=>tp.trans_le (inside hx)
  have q:=interior (fun x=>f x*c x) (fun p=>(fs p).mul (cs p)) ck.mul_left (tsupport_mul_subset_left.trans supp)
  have eq:∀x,actualPiecewiseSwitchedWeightedAt (A:=A) d j (fun y=>f y*c y) x=(1-actualSpinSmoothTailCutoff T (s x))*actualPiecewiseSwitchedWeightedAt (A:=A) d j c x-actualSpinTailCutoffSlope T (s x)*(c x*actualDoubleSwitchedPairing (A:=A) j s x):=fun x=>actual_spin_inner_cutoff_product_reads_the_actual_doubled_weak_divergence_and_only_the_true_original_normal_slot d j c s cs ss T x
  exact (integral_congr_ae (ae_of_all _ (fun x=>(eq x).symm))).trans q

#print axioms actual_spin_inner_cutoff_product_reads_the_actual_doubled_weak_divergence_and_only_the_true_original_normal_slot
#print axioms actual_spin_the_C30R_selected_half_genuine_interior_weak_law_extends_across_its_compact_seam_using_the_true_tangent_Maxwell_and_vanishing_switch_slots
end
end EMClassification.Tod3.SpinEnd
