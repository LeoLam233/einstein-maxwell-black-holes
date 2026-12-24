import C30RTod5TheTrueOddFiniteRegraphUsesTheSameLocalWeakEquationWithItsNonstationarySourceAcrossTheOriginalPlaneR3

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "V" => SpaceModel

theorem c30rTod5_the_literal_odd_written_jet_is_the_actual_full_first_jet_of_its_own_reflected_height
    (u:V→ℝ)(x:V):
    actualGraphOddJet u x=actualGraphFullJetDisplay (actualGraphOddExtension u) x:=by
  unfold actualGraphOddJet actualGraphFullJetDisplay
  have slope:(WithLp.toLp 2 (fun i:Ix3=>fderiv ℝ (actualGraphOddExtension u) x (endUnitAxis i)):V)=
      horizonWrittenDualVector (fderiv ℝ (actualGraphOddExtension u) x):=by
    apply PiLp.ext
    intro i
    change fderiv ℝ (actualGraphOddExtension u) x (endUnitAxis i)=
      (horizonWrittenDualVector (fderiv ℝ (actualGraphOddExtension u) x)) i
    unfold horizonWrittenDualVector
    rw [endUnitAxis_basis]
  rw [slope]

private theorem c30rTod5_original_open_piece_padded_scalar_measurable
    (D:Set V)(Do:IsOpen D)(f:V→ℝ)(fC:ContinuousOn f D):
    Measurable (D.indicator f):=by
  classical
  let q:=D.piecewise f (fun _=>0)
  have eq:D.indicator f=q:=by
    funext x
    by_cases X:x∈D
    · rw [indicator_of_mem X,show q x=f x from piecewise_eq_of_mem _ _ _ X]
    · rw [indicator_of_notMem X,show q x=0 from piecewise_eq_of_notMem _ _ _ X]
  rw [eq]
  exact fC.measurable_piecewise (g:=fun _=>0) continuousOn_const Do.measurableSet

/-- The true fluxes and nonstationary height source of the old
signed graph make every compact weak test genuinely integrable.
Only the local physical compact pressure/jet price is used; no
regularity or integrability across a fictitious angular boundary
is added. The genuine reflecting plane has zero native volume. -/
theorem c30rTod5_the_actual_bounded_finite_reflection_jet_and_its_two_smooth_halves_pay_the_native_weak_test_integrability_on_the_same_signed_room
    (G:Cov2)(O K:Set V)(Oo:IsOpen O)(Kc:IsCompact K)(KO:K⊆O)(u:V→ℝ)
    (A:ℝ)(A0:0≤A)
    (smoothF:∀i:Ix3,ContinuousOn (fun x=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphOddJet u x)) (O∩{x:V|x 0≠0}))
    (smoothS:ContinuousOn (fun x=>actualGraphVerticalOriginalLowerSource G (actualGraphOddJet u x)) (O∩{x:V|x 0≠0}))
    (boundF:∀i:Ix3,∀x∈K,x 0≠0→|actualGraphVerticalFrozenJetFlux G i.succ (actualGraphOddJet u x)|≤A)
    (boundS:∀x∈K,x 0≠0→|actualGraphVerticalOriginalLowerSource G (actualGraphOddJet u x)|≤A):
    let F:=c30rTod5TrueOddLocalVerticalFlux G O u
    let S:=c30rTod5TrueOddLocalVerticalSource G O u
    let rawF:=fun (x:V) (i:Ix3)=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphOddJet u x)
    (∀i,IntegrableOn (fun x=>F x i) K volume) ∧ IntegrableOn S K volume ∧
    (∀i,IntegrableOn (fun x=>rawF x i) K volume) ∧
    IntegrableOn (actualGraphVerticalOriginalLowerSource G∘actualGraphOddJet u) K volume ∧
    ∀ψ:V→ℝ,ContDiff ℝ ∞ ψ→tsupport ψ⊆K→
      Integrable (stationaryGraphWeakIntegrand F S ψ) volume:=by
  classical
  intro F S rawF
  let D:=O∩{x:V|x 0≠0}
  have Do:IsOpen D:=Oo.inter (isClosed_singleton.isOpen_compl.preimage (PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0))
  have fm(i:Ix3):Measurable (fun x=>F x i):=by
    let f:=fun x:V=>actualGraphVerticalFrozenJetFlux G i.succ (actualGraphOddJet u x)
    have eq:(fun x=>F x i)=D.indicator f:=by
      funext x
      by_cases h:x∈D
      · have k:x∈O ∧ x 0≠0:=h
        rw [indicator_of_mem h]
        simp only [F,c30rTod5TrueOddLocalVerticalFlux,if_pos k,f]
      · have k:¬(x∈O ∧ x 0≠0):=h
        rw [indicator_of_notMem h]
        simp only [F,c30rTod5TrueOddLocalVerticalFlux,if_neg k]
    rw [eq]
    exact c30rTod5_original_open_piece_padded_scalar_measurable D Do f (smoothF i)
  have sm:Measurable S:=by
    let f:=fun x:V=>actualGraphVerticalOriginalLowerSource G (actualGraphOddJet u x)
    have eq:S=D.indicator f:=by
      funext x
      by_cases h:x∈D
      · have k:x∈O ∧ x 0≠0:=h
        rw [indicator_of_mem h]
        simp only [S,c30rTod5TrueOddLocalVerticalSource,if_pos k,f]
      · have k:¬(x∈O ∧ x 0≠0):=h
        rw [indicator_of_notMem h]
        simp only [S,c30rTod5TrueOddLocalVerticalSource,if_neg k]
    rw [eq]
    exact c30rTod5_original_open_piece_padded_scalar_measurable D Do f smoothS
  have fB(i:Ix3)(x:V)(X:x∈K):|F x i|≤A:=by
    by_cases h:x 0=0
    · simp [F,c30rTod5TrueOddLocalVerticalFlux,h,A0]
    · have Y:x∈O ∧ x 0≠0:=⟨KO X,h⟩
      exact (by simpa only [F,c30rTod5TrueOddLocalVerticalFlux,if_pos Y] using boundF i x X h)
  have sB(x:V)(X:x∈K):|S x|≤A:=by
    by_cases h:x 0=0
    · simp [S,c30rTod5TrueOddLocalVerticalSource,h,A0]
    · have Y:x∈O ∧ x 0≠0:=⟨KO X,h⟩
      simpa only [S,c30rTod5TrueOddLocalVerticalSource,if_pos Y] using boundS x X h
  let μ:Measure V:=volume.restrict K
  haveI:IsFiniteMeasure μ:=⟨by simpa only [μ,Measure.restrict_apply MeasurableSet.univ,univ_inter] using
    (Kc.measure_lt_top (μ:=volume))⟩
  have kAe:∀ᵐ x ∂μ,x∈K:=ae_restrict_mem Kc.measurableSet
  have plane:∀ᵐ x ∂μ,x 0≠0:=ae_mono (Measure.restrict_le_self) actualGraphFace_ae_nonzero_normal
  have fI(i:Ix3):Integrable (fun x=>F x i) μ:=
    (integrable_const A).mono' (fm i).aestronglyMeasurable (kAe.mono (fun x X=>by
      simpa only [Real.norm_eq_abs] using fB i x X))
  have sI:Integrable S μ:=
    (integrable_const A).mono' sm.aestronglyMeasurable (kAe.mono (fun x X=>by
      simpa only [Real.norm_eq_abs] using sB x X))
  have sameF(i:Ix3):(fun x=>F x i)=ᵐ[μ](fun x=>rawF x i):=by
    filter_upwards [kAe,plane] with x X h
    have Y:x∈O ∧ x 0≠0:=⟨KO X,h⟩
    simp only [F,rawF,c30rTod5TrueOddLocalVerticalFlux,if_pos Y]
  have sameS:S=ᵐ[μ](actualGraphVerticalOriginalLowerSource G∘actualGraphOddJet u):=by
    filter_upwards [kAe,plane] with x X h
    have Y:x∈O ∧ x 0≠0:=⟨KO X,h⟩
    simp only [S,c30rTod5TrueOddLocalVerticalSource,if_pos Y,Function.comp_apply]
  refine ⟨fI,sI,fun i=>(fI i).congr (sameF i),sI.congr sameS,?_⟩
  intro ψ ψC ψK
  have dC(i:Ix3):Continuous (chartDirectional (endUnitAxis i) ψ):=
    ((ContinuousLinearMap.apply ℝ ℝ (endUnitAxis i)).continuous.comp (ψC.continuous_fderiv (by simp)))
  let B:=stationaryGraphWeakIntegrand F S ψ
  have BM:Measurable B:=by
    unfold B stationaryGraphWeakIntegrand
    have finite (a:Finset Ix3):Measurable (fun x=>∑i∈a,F x i*chartDirectional (endUnitAxis i) ψ x):=by
      classical
      induction a using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (measurable_const : Measurable (fun _:V=>(0:ℝ)))
      | insert j b jb ih =>
          have fn:(fun x:V=>∑i∈insert j b,F x i*chartDirectional (endUnitAxis i) ψ x)=
              ((fun x:V=>F x j)*chartDirectional (endUnitAxis j) ψ +
                fun x:V=>∑i∈b,F x i*chartDirectional (endUnitAxis i) ψ x):=by
            funext x
            change (∑i∈insert j b,F x i*chartDirectional (endUnitAxis i) ψ x)=
              F x j*chartDirectional (endUnitAxis j) ψ x+
                ∑i∈b,F x i*chartDirectional (endUnitAxis i) ψ x
            exact Finset.sum_insert jb
          rw [fn]
          exact ((fm j).mul (dC j).measurable).add ih
    exact (finite Finset.univ).add (sm.mul ψC.continuous.measurable)
  have ex(f:V→ℝ)(fC:Continuous f):∃n≥0,∀x∈K,|f x|≤n:=by
    by_cases k:K.Nonempty
    · obtain ⟨x,hX,m⟩:=Kc.exists_isMaxOn k fC.continuousOn.abs
      exact ⟨|f x|,abs_nonneg _,fun y Y=>m Y⟩
    · exact ⟨0,le_rfl,fun y Y=>(k ⟨y,Y⟩).elim⟩
  obtain ⟨H,H0,Hb⟩:=ex ψ ψC.continuous
  choose D₀ Dp Dr using fun i:Ix3=>ex _ (dC i)
  let C:=A*((∑i:Ix3,D₀ i)+H)
  have IB:Integrable B μ:=by
    apply (integrable_const C).mono' BM.aestronglyMeasurable
    filter_upwards [kAe] with x X
    change |(∑i:Ix3,F x i*chartDirectional (endUnitAxis i) ψ x)+S x*ψ x|≤_
    calc
      _≤(∑i:Ix3,|F x i*chartDirectional (endUnitAxis i) ψ x|)+|S x*ψ x|:=
        (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
      _≤(∑i:Ix3,A*D₀ i)+A*H:=add_le_add (Finset.sum_le_sum (fun i _=>by
        rw [abs_mul];exact mul_le_mul (fB i x X) (Dr i x X) (abs_nonneg _) A0)) (by
          rw [abs_mul];exact mul_le_mul (sB x X) (Hb x X) (abs_nonneg _) A0)
      _=C:=by dsimp [C];rw [mul_add,Finset.mul_sum]
  have I:(Integrable (K.indicator B) volume):=(integrable_indicator_iff Kc.measurableSet).mpr IB
  apply I.congr
  apply Eventually.of_forall
  intro x
  by_cases X:x∈K
  · exact indicator_of_mem X _
  · rw [indicator_of_notMem X]
    exact (actualGraphFace_integrand_vanish_of_no_support F S ψ x (fun Y=>X (ψK Y))).symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_literal_odd_written_jet_is_the_actual_full_first_jet_of_its_own_reflected_height
#print axioms EMClassification.Tod4.c30rTod5_the_actual_bounded_finite_reflection_jet_and_its_two_smooth_halves_pay_the_native_weak_test_integrability_on_the_same_signed_room
