import integration_tod3.StationaryRankHodge
import integration_tod3.StationaryHodgeComplex
import integration_tod3.StationaryOriginalContractions

/-! Combined §5 rank-one Maxwell pullback, exact Hodge relation
on the same deformed metric, and the true original-chart Maxwell
equations after taking real part. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open scoped Topology
noncomputable section

def realToComplexSlot (T : V4) : One := fun i=>(T i:ℂ)

def rankUnscaledField (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (Z : SpaceTimeModel→Two) (x : SpaceTimeModel) : Two :=
  pullActualTwo (fun a i=>(actualRankA (T x) (w x) (D x) a i : ℂ)) (Z x)

def rankScaledField (χbar : SpaceTimeModel→ℂ) (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (Z : SpaceTimeModel→Two) (x : SpaceTimeModel) : Two :=
  scaleForm (χbar x) (rankUnscaledField T w D Z x)

theorem actual_rankUnscaled_re (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (Z : SpaceTimeModel→Two) :
    readRealTwo (rankUnscaledField T w D Z)=rankPullCov T w D (readRealTwo Z) := by
  funext x
  ext i j
  exact actual_rank_complex_as_real_Pull (actualRankA (T x) (w x) (D x)) (Z x) i j

theorem actual_rankUnscaled_im (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (Z : SpaceTimeModel→Two) :
    readImagTwo (rankUnscaledField T w D Z)=rankPullCov T w D (readImagTwo Z) := by
  funext x
  ext i j
  exact actual_rank_complex_as_imag_Pull (actualRankA (T x) (w x) (D x)) (Z x) i j

theorem actual_rank_Hodge_dual_pair (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (g : Cov2) (Z : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (hD : 0<D x) (hW : (∑ i,T x i*w x i)=1-D x) (hg : (g x).det<0)
    (hRe : hodgeTwo g (readRealTwo Z) x=readImagTwo Z x)
    (hIm : hodgeTwo g (readImagTwo Z) x= -(readRealTwo Z x)) :
    hodgeTwo (transformedPhysicalMetric T w D g) (readRealTwo (rankUnscaledField T w D Z)) x =
      readImagTwo (rankUnscaledField T w D Z) x ∧
    hodgeTwo (transformedPhysicalMetric T w D g) (readImagTwo (rankUnscaledField T w D Z)) x =
      -(readRealTwo (rankUnscaledField T w D Z) x) := by
  rw [actual_rankUnscaled_re,actual_rankUnscaled_im]
  constructor
  · rw [actual_rank_pull_Hodge T w D g (readRealTwo Z) x hD hW hg,hRe]
    rfl
  · rw [actual_rank_pull_Hodge T w D g (readImagTwo Z) x hD hW hg,hIm]
    unfold rankPullCov
    rw [Matrix.mul_neg,Matrix.neg_mul]

theorem actual_rank_phase_Hodge
    (χbar : SpaceTimeModel→ℂ) (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (g : Cov2) (Z : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (hD : 0<D x) (hW : (∑ i,T x i*w x i)=1-D x) (hg : (g x).det<0)
    (hRe : hodgeTwo g (readRealTwo Z) x=readImagTwo Z x)
    (hIm : hodgeTwo g (readImagTwo Z) x= -(readRealTwo Z x)) :
    hodgeTwo (transformedPhysicalMetric T w D g) (readRealTwo (rankScaledField χbar T w D Z)) x =
      readImagTwo (rankScaledField χbar T w D Z) x := by
  obtain ⟨h1,h2⟩ := actual_rank_Hodge_dual_pair T w D g Z x hD hW hg hRe hIm
  exact actual_point_Hodge_after_complex_scaling (transformedPhysicalMetric T w D g)
    (rankUnscaledField T w D Z) χbar x h1 h2

theorem actual_rank_complex_columns (T w : V4) (D : ℝ) (a i : Ix4) :
    (actualRankA T w D a i:ℂ)=rankAxis (realToComplexSlot T) (realToComplexSlot w) (D:ℂ) a i := by
  unfold actualRankA rankAxis realToComplexSlot
  simp only [Matrix.add_apply,rankTerm_slot,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  by_cases e : a=i <;> simp [Matrix.one_apply,e]

theorem actual_rankScaled_displayed_complex
    (χ χbar : SpaceTimeModel→ℂ) (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (Z : SpaceTimeModel→Two) (P : SpaceTimeModel→One) (x : SpaceTimeModel)
    (hD : 0<D x) (Dread : (D x:ℂ)=χbar x*χ x) (Zs : skew (Z x))
    (hP : ∀ i,iTwo (realToComplexSlot (T x)) (Z x) i=χ x*P x i) :
    rankScaledField χbar T w D Z x=newField (χbar x) (Z x) (realToComplexSlot (w x)) (P x) := by
  funext i j
  unfold rankScaledField rankUnscaledField scaleForm
  simp only [actual_rank_complex_columns]
  exact actual_rank_newField (χ x) (χbar x) (D x:ℂ) _ _ _ (Z x)
    (Complex.ofReal_ne_zero.mpr hD.ne') Dread Zs hP i j

theorem actual_rank_field_Physical_Maxwell
    (χbar : SpaceTimeModel→ℂ) (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (g : Cov2) (Z : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (germ : ∀ᶠ y in 𝓝 x,0<D y ∧ ((∑ i,T y i*w y i)=1-D y) ∧ (g y).det<0 ∧
      hodgeTwo g (readRealTwo Z) y=readImagTwo Z y ∧
      hodgeTwo g (readImagTwo Z) y= -(readRealTwo Z y))
    (Pd : ∀ i j,DifferentiableAt ℝ (fun y=>rankScaledField χbar T w D Z y i j) x)
    (Pc : dTwo (dChartTwo (rankScaledField χbar T w D Z) x)=0) :
    (∀ i j k,exteriorDerivative (readRealTwo (rankScaledField χbar T w D Z)) x i j k=0) ∧
    (∀ i j k,exteriorDerivative (hodgeTwo (transformedPhysicalMetric T w D g)
      (readRealTwo (rankScaledField χbar T w D Z))) x i j k=0) := by
  exact actual_auxiliary_Maxwell_pair_on_chart (transformedPhysicalMetric T w D g)
    (rankScaledField χbar T w D Z) x Pd Pc
      (germ.mono (fun y h=>actual_rank_phase_Hodge χbar T w D g Z y h.1 h.2.1 h.2.2.1
        h.2.2.2.1 h.2.2.2.2))

#print axioms actual_rank_Hodge_dual_pair
#print axioms actual_rankScaled_displayed_complex
#print axioms actual_rank_field_Physical_Maxwell
end
end EMClassification.Tod3.StationaryTransform

