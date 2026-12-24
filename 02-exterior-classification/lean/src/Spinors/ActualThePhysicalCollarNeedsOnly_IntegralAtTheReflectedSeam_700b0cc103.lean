import integration_tod3.SpinActualTrueOriginalHalfLocalMaxwellComponentsInTheirOwnPhysicalChartsGiveAllInteriorCompactWeakStokesTestsWithoutDataOrSmoothnessOnTheCopy
import integration_tod3.SpinActualOneSidedPhysicalInteriorStokesAndTheFirstNormalJetAtTheTrueCompactC30RSeamImplyTheGlobalWeakSwitchedCurrentLaw

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinCompactness SpinRegularization SpinWeak RestHarmonic SwitchedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M]

/-- The true switched divergence may have jumps at ties and at the face.
Its measurability and integrability on smooth compact tests are conclusions. -/
theorem actual_spin_the_original_interior_tested_rows_and_a_bound_on_the_compact_face_already_give_the_global_bulk_integrability
    (U:Set M) (s:M→ℝ) (sc:Continuous s) (ss:restActualSpatialWrittenSmooth A s) (side:U={x|0<s x})
    (d:M→ℝ) (j:M→SpaceModel) (zero:∀x∉U,d x=0 ∧ j x=0)
    (c:M→ℝ) (cs:restActualSpatialWrittenSmooth A c) (ck:HasCompactSupport c)
    (L:ℝ) (ln:0≤L)
    (bound:∀x∈tsupport c,x∈U→s x≤2→|actualPiecewiseSwitchedWeightedAt (A:=A) d j c x|≤L)
    (native:∀χ:M→ℝ,restActualSpatialWrittenSmooth A χ→HasCompactSupport χ→tsupport χ⊆U→Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j χ) A.volume):
    Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j c) A.volume:=by
  classical
  let _ : IsLocallyFiniteMeasure A.volume:=A.volume_locallyFinite
  let a:=actualPiecewiseSwitchedWeightedAt (A:=A) d j c
  let δ:=fun n:ℕ=>1/((n:ℝ)+1)
  let f:=fun n x=>1-actualSpinSmoothTailCutoff (δ n) (s x)
  let t:=fun n=>actualPiecewiseSwitchedWeightedAt (A:=A) d j (fun x=>f n x*c x)
  have dp (n:ℕ):0<δ n:=by dsimp only [δ];positivity
  have ti (n:ℕ):Integrable (t n) A.volume:=by
    have fs:restActualSpatialWrittenSmooth A (f n):=fun p=>contDiffOn_const.sub ((actual_spin_smooth_tail_cutoff_profile (δ n)).comp_contDiffOn (ss p))
    have supp:tsupport (f n)⊆U:=by
      have K:tsupport (f n)⊆{x|δ n≤s x}:=by
        apply closure_minimal _ (isClosed_le continuous_const sc)
        intro x hx
        by_contra late
        have small:s x≤δ n:=(lt_of_not_ge (show ¬δ n≤s x from late)).le
        apply hx
        change 1-actualSpinSmoothTailCutoff (δ n) (s x)=0
        rw [(actual_spin_smooth_tail_cutoff_reads _ _ (dp n)).2.2.1 small,sub_self]
      rw [side]
      exact fun x hx=>(dp n).trans_le (K hx)
    exact native _ (fun p=>(fs p).mul (cs p)) ck.mul_left (tsupport_mul_subset_left.trans supp)
  have eq (n:ℕ) (x:M) (big:2*δ n<s x):t n x=a x:=by
    have p:=actual_spin_inner_cutoff_product_reads_the_actual_doubled_weak_divergence_and_only_the_true_original_normal_slot (A:=A) d j c s cs ss (δ n) x
    change t n x = (1-actualSpinSmoothTailCutoff (δ n) (s x))*a x-actualSpinTailCutoffSlope (δ n) (s x)*(c x*actualDoubleSwitchedPairing (A:=A) j s x) at p
    simpa only [(actual_spin_smooth_tail_cutoff_reads _ _ (dp n)).2.2.2 big.le,actual_spin_tail_cutoff_slope_has_exact_support _ _ (dp n) (Or.inr big),sub_zero,one_mul,zero_mul] using p
  have z (x:M) (out:x∉U):∀χ:M→ℝ,actualPiecewiseSwitchedWeightedAt (A:=A) d j χ x=0:=fun χ=>by simp [actualPiecewiseSwitchedWeightedAt,(zero x out).1,(zero x out).2]
  have dz:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have am:AEStronglyMeasurable a A.volume:=by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(ti n).aestronglyMeasurable)
    refine ae_of_all _ (fun x=>?_ )
    apply tendsto_const_nhds.congr'
    by_cases ux:x∈U
    · have xp:0<s x:=by simpa only [side,Set.mem_ofPred_eq] using ux
      filter_upwards [dz.eventually_lt_const (half_pos xp)] with n hn
      exact (eq n x (by linarith only [hn])).symm
    · exact Eventually.of_forall (fun _=>(z x ux c).trans (z x ux _).symm)
  let K:=tsupport c
  have km:MeasurableSet K:=(isClosed_tsupport _).measurableSet
  have ci:Integrable (K.indicator (fun _:M=>L)) A.volume:=(integrable_indicator_iff km).mpr (integrableOn_const ck.measure_lt_top.ne)
  apply ((ti 0).abs.add ci).mono' am
  refine ae_of_all _ (fun x=>?_ )
  change ‖a x‖≤|t 0 x|+K.indicator (fun _:M=>L) x
  rw [Real.norm_eq_abs]
  by_cases xk:x∈K
  · rw [indicator_of_mem xk]
    by_cases ux:x∈U
    · by_cases small:s x≤2
      · exact (bound x xk ux small).trans (le_add_of_nonneg_left (abs_nonneg _))
      · have big:2*δ 0<s x:=by simpa [δ] using lt_of_not_ge small
        rw [eq 0 x big]
        exact le_add_of_nonneg_right ln
    · change |actualPiecewiseSwitchedWeightedAt (A:=A) d j c x|≤_
      rw [z x ux,abs_zero]
      exact add_nonneg (abs_nonneg _) ln
  · rw [indicator_of_notMem xk,add_zero]
    change |actualPiecewiseSwitchedWeightedAt (A:=A) d j c x|≤_
    rw [actual_piecewise_physical_cutoff_current_zero_off_support d j c xk,abs_zero]
    exact abs_nonneg _
#print axioms actual_spin_the_original_interior_tested_rows_and_a_bound_on_the_compact_face_already_give_the_global_bulk_integrability
end
end EMClassification.Tod3.SpinEnd
