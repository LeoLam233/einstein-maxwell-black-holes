import TOD4_GRAPH_MEAN_CURVATURE_R8
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! C30R Appendix graph difference quotients in actual jet variables.
The two split terms are the real spatial and slope derivatives of
the same coefficient, averaged on the whole admissible chord. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Interval
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def stationaryJetChord (x p e q : E) (h θ : ℝ) : E×E :=
  (x,p)+(θ*h) • (e,q)

def stationaryJetAveragedDerivative
    (F : E×E → ℝ) (x p e q : E) (h : ℝ) (d : E×E) : ℝ :=
  ∫ t in (0:ℝ)..1, fderiv ℝ F (stationaryJetChord x p e q h t) d

theorem actualStationaryJetChord_difference
    (F : E×E → ℝ) (x p e q : E) (h : ℝ) (hh : h ≠ 0)
    (hDiff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ F (stationaryJetChord x p e q h t))
    (hInt : IntervalIntegrable (fun t => fderiv ℝ F (stationaryJetChord x p e q h t) (e,q))
      volume 0 1) :
    (F (x+h • e,p+h • q)-F (x,p))/h =
      stationaryJetAveragedDerivative F x p e q h (e,q) := by
  let γ := stationaryJetChord x p e q h
  let L : ℝ →L[ℝ] E×E := (1 : ℝ →L[ℝ] ℝ).smulRight (h • (e,q))
  have hLine (t : ℝ) : HasDerivAt γ (h • (e,q)) t := by
    have hD : HasFDerivAt (L : ℝ → E×E) L t := L.hasFDerivAt
    have hv := (hD.const_add (x,p)).hasDerivAt
    have he : (fun s : ℝ => (x,p)+L s) = γ := by
      funext s
      simp [L,γ,stationaryJetChord,smul_smul]
    have hL : L 1=h • (e,q) := by simp [L]
    change HasDerivAt (fun s : ℝ => (x,p)+L s) (L 1) t at hv
    rw [he,hL] at hv
    exact hv
  have hF (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (F ∘ γ) (h*fderiv ℝ F (γ t) (e,q)) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have d := (hDiff t ht).hasFDerivAt.comp_hasDerivAt t (hLine t)
    simpa only [map_smul,smul_eq_mul] using d
  have hcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hInt.const_mul h)
  have h0 : γ 0=(x,p) := by simp [γ,stationaryJetChord]
  have h1 : γ 1=(x+h • e,p+h • q) := by simp [γ,stationaryJetChord]
  rw [Function.comp_apply,Function.comp_apply,h0,h1,intervalIntegral.integral_const_mul] at hcalc
  apply (div_eq_iff hh).mpr
  exact hcalc.symm.trans (mul_comm _ _)

theorem actualStationaryJetChord_split
    (F : E×E → ℝ) (x p e q : E) (h : ℝ)
    (hI : IntervalIntegrable (fun t => fderiv ℝ F (stationaryJetChord x p e q h t) (e,0))
      volume 0 1)
    (hJ : IntervalIntegrable (fun t => fderiv ℝ F (stationaryJetChord x p e q h t) (0,q))
      volume 0 1) :
    stationaryJetAveragedDerivative F x p e q h (e,q) =
      stationaryJetAveragedDerivative F x p e q h (e,0) +
        stationaryJetAveragedDerivative F x p e q h (0,q) := by
  unfold stationaryJetAveragedDerivative
  rw [←intervalIntegral.integral_add hI hJ]
  apply intervalIntegral.integral_congr
  intro t _
  have hp : (e,q)=(e,0)+(0,q) := by simp
  change fderiv ℝ F (stationaryJetChord x p e q h t) (e,q) = _
  exact congrArg (fun w : E×E => fderiv ℝ F (stationaryJetChord x p e q h t) w) hp |>.trans (map_add _ _ _)

theorem actualStationaryGraph_slopeSecant
    (F : E×E → ℝ) (p : E → E) (x e : E) (h : ℝ) (hh : h ≠ 0)
    (q : E) (hq : p (x+h • e)=p x+h • q)
    (hDiff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ F (stationaryJetChord x (p x) e q h t))
    (hI : IntervalIntegrable (fun t => fderiv ℝ F (stationaryJetChord x (p x) e q h t) (e,0))
      volume 0 1)
    (hJ : IntervalIntegrable (fun t => fderiv ℝ F (stationaryJetChord x (p x) e q h t) (0,q))
      volume 0 1) :
    (F (x+h • e,p (x+h • e))-F (x,p x))/h =
      stationaryJetAveragedDerivative F x (p x) e q h (0,q) +
      stationaryJetAveragedDerivative F x (p x) e q h (e,0) := by
  have hIJ : IntervalIntegrable
    (fun t => fderiv ℝ F (stationaryJetChord x (p x) e q h t) (e,q)) volume 0 1 := by
    have he : (fun t => fderiv ℝ F (stationaryJetChord x (p x) e q h t) (e,q)) =
        (fun t => fderiv ℝ F (stationaryJetChord x (p x) e q h t) (e,0)) +
        (fun t => fderiv ℝ F (stationaryJetChord x (p x) e q h t) (0,q)) := by
      funext t
      have hp : (e,q)=(e,0)+(0,q) := by simp
      conv_lhs => rw [hp,map_add]
      rfl
    rw [he]
    exact hI.add hJ
  rw [hq,actualStationaryJetChord_difference F x (p x) e q h hh hDiff hIJ,
    actualStationaryJetChord_split F x (p x) e q h hI hJ,add_comm]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualStationaryJetChord_difference
#print axioms EMClassification.Tod4.actualStationaryJetChord_split
#print axioms EMClassification.Tod4.actualStationaryGraph_slopeSecant