import TOD4_GRAPH_APPENDIX_FULL_JET_SECANT_R3
import TOD4_GRAPH_ACTUAL_WEAK_DIFFERENCE_QUOTIENT_R2

/-! Actual chord-average coefficients, with all six loads derived
from the same two ends of the same graph. Their spatial
measurability and bounds do not require pointwise differentiability
of the Lipschitz graph. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff Interval
noncomputable section

def actualGraphSpatialLiftSlope (u : SpaceModel→ℝ) (x : SpaceModel) : SpaceModel :=
  horizonWrittenDualVector (fderiv ℝ u x)

def actualGraphOriginalChord
    (u : SpaceModel→ℝ) (e : SpaceModel) (h : ℝ) (x : SpaceModel) (s : ℝ) : ActualGraphFullJet :=
  (1-s) • actualGraphFullJetDisplay u x+s • actualGraphFullJetDisplay u (x+h • e)

def actualGraphChordAverage
    (F : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ) (e : SpaceModel) (h : ℝ)
    (d : ActualGraphFullJet) (x : SpaceModel) : ℝ :=
  ∫ t in (0:ℝ)..1,fderiv ℝ F (actualGraphOriginalChord u e h x t) d

theorem actualGraph_original_jet_measurable (u : SpaceModel→ℝ) (hu : Continuous u) :
    Measurable (actualGraphFullJetDisplay u) := by
  have hD : Measurable (actualGraphSpatialLiftSlope u) := by
    let f := fun (i : Ix3) (x : SpaceModel)=>
      (fderiv ℝ u x (endUnitAxis i)) • endUnitAxis i
    have hm (i : Ix3) : Measurable (f i) :=
      (measurable_fderiv_apply_const ℝ u (endUnitAxis i)).smul measurable_const
    have hs (s : Finset Ix3) : Measurable (fun x=>∑ i∈s,f i x) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (measurable_const : Measurable (fun _ : SpaceModel=>(0:SpaceModel)))
      | @insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using (show Measurable (fun x=>f i x+∑ j∈s,f j x) from (hm i).add ih)
    have hE : actualGraphSpatialLiftSlope u=(fun x=>∑ i : Ix3,f i x) := by
      funext x
      let A := actualGraphSpatialLiftSlope u x
      change A=_
      calc
        A = ∑ i : Ix3,A i • endUnitAxis i := (sum_smul_endUnitAxis A).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          have E : A i=fderiv ℝ u x (endUnitAxis i) := by
            rw [endUnitAxis_basis]
            rfl
          rw [E]

    rw [hE]
    exact hs Finset.univ
  exact measurable_id.prodMk (hu.measurable.prodMk hD)

theorem actualGraph_chord_average_measurable
    (F : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ) (hu : Continuous u) (e : SpaceModel)
    (h : ℝ) (d : ActualGraphFullJet) :
    Measurable (actualGraphChordAverage F u e h d) := by
  let μ := graphUnitIntervalMeasure
  let _ : IsProbabilityMeasure μ := graphUnitIntervalMeasure_probability
  let J := fun a : SpaceModel×ℝ=>actualGraphOriginalChord u e h a.1 a.2
  let g := fun a : SpaceModel×ℝ=>fderiv ℝ F (J a) d
  have y : Measurable (actualGraphFullJetDisplay u) := actualGraph_original_jet_measurable u hu
  have hJ : Measurable J := by
    unfold J actualGraphOriginalChord
    exact ((measurable_const.sub measurable_snd).smul (y.comp measurable_fst)).add
      (measurable_snd.smul (y.comp (measurable_fst.add measurable_const)))
  have G : Measurable g := (measurable_fderiv_apply_const ℝ F d).comp hJ
  have H : StronglyMeasurable (fun x : SpaceModel=>∫ t,g (x,t) ∂μ) :=
    G.stronglyMeasurable.integral_prod_right'
  have E : actualGraphChordAverage F u e h d=(fun x=>∫ t,g (x,t) ∂μ) := by
    funext x
    unfold actualGraphChordAverage
    rw [intervalIntegral.integral_of_le zero_le_one]
    rfl
  rw [E]
  exact H.measurable

theorem actualGraph_true_chord_average_abs_bound
    (F : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ) (e : SpaceModel) (h : ℝ)
    (d : ActualGraphFullJet) (x : SpaceModel) (C : ℝ)
    (hI : IntervalIntegrable (fun t=>fderiv ℝ F (actualGraphOriginalChord u e h x t) d) volume 0 1)
    (hB : ∀ t∈Icc (0:ℝ) 1,|fderiv ℝ F (actualGraphOriginalChord u e h x t) d|≤C) :
    |actualGraphChordAverage F u e h d x|≤C := by
  let μ := graphUnitIntervalMeasure
  let f := fun t=>fderiv ℝ F (actualGraphOriginalChord u e h x t) d
  let _ : IsProbabilityMeasure μ := graphUnitIntervalMeasure_probability
  have i : Integrable f μ := hI.1
  have H : ∀ᵐ t ∂μ,|f t|≤C :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun t ht=>hB t (Ioc_subset_Icc_self ht))
  have price := integral_mono_ae i.abs (integrable_const C) H
  have hVal : (∫ t,C ∂μ)=C := by simp
  rw [hVal] at price
  have n := norm_integral_le_integral_norm (μ:=μ) f
  have E : actualGraphChordAverage F u e h d x=∫ t,f t ∂μ := by
    unfold actualGraphChordAverage
    exact intervalIntegral.integral_of_le zero_le_one
  rw [E]
  exact (by simpa only [Real.norm_eq_abs] using n : |∫ t,f t ∂μ|≤∫ t,|f t| ∂μ).trans price

theorem actualGraph_original_chord_exact_segment
    (u : SpaceModel→ℝ) (x e : SpaceModel) (h : ℝ) (hh : h≠0) (t : ℝ) :
    actualGraphOriginalChord u e h x t=
      actualGraphFullJetSegment (actualGraphFullJetDisplay u x)
        (e,actualGraphDifferenceQuotient u e h x,
          h⁻¹ • (actualGraphSpatialLiftSlope u (x+h • e)-actualGraphSpatialLiftSlope u x)) h t := by
  have J : actualGraphFullJetDisplay u (x+h • e)=actualGraphFullJetDisplay u x+h •
      (e,actualGraphDifferenceQuotient u e h x,
        h⁻¹ • (actualGraphSpatialLiftSlope u (x+h • e)-actualGraphSpatialLiftSlope u x)) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · change u (x+h • e)=u x+h*((u (x+h • e)-u x)/h)
        field_simp [hh]; ring
      · change actualGraphSpatialLiftSlope u (x+h • e)=actualGraphSpatialLiftSlope u x+
          h • (h⁻¹ • (actualGraphSpatialLiftSlope u (x+h • e)-actualGraphSpatialLiftSlope u x))
        rw [smul_smul,mul_inv_cancel₀ hh,one_smul]
        abel
  unfold actualGraphOriginalChord actualGraphFullJetSegment
  conv_lhs => rw [J,smul_add,sub_smul,one_smul,smul_smul]
  abel

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_jet_measurable
#print axioms EMClassification.Tod4.actualGraph_chord_average_measurable
#print axioms EMClassification.Tod4.actualGraph_true_chord_average_abs_bound
#print axioms EMClassification.Tod4.actualGraph_original_chord_exact_segment
