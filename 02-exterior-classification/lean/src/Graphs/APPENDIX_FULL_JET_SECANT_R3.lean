import TOD4_GRAPH_CHORD_LINEARIZATION_R2
import TOD4_GRAPH_H2_DIFFERENCE_QUOTIENT_ENERGY_R3
import TOD6_HORIZON_LOG_VECTOR_DATA_BOUNDED_R3

/-! The actual original (x,height,gradient) chord, including all
three lower-order loads of the quasilinear graph equation. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators Interval
noncomputable section

abbrev ActualGraphFullJet := SpaceModel×ℝ×SpaceModel

def actualGraphFullJetDisplay (u : SpaceModel→ℝ) (x : SpaceModel) : ActualGraphFullJet :=
  (x,u x,horizonWrittenDualVector (fderiv ℝ u x))

def actualGraphFullJetSegment (J D : ActualGraphFullJet) (h t : ℝ) : ActualGraphFullJet :=
  J+(t*h) • D

theorem actualGraph_difference_quotient_same_gradient
    (u : SpaceModel→ℝ) (x e : SpaceModel) (h : ℝ)
    (hu : DifferentiableAt ℝ u x) (hu' : DifferentiableAt ℝ u (x+h • e)) (a : SpaceModel) :
    fderiv ℝ (actualGraphDifferenceQuotient u e h) x a=
      ((fderiv ℝ u (x+h • e)) a-(fderiv ℝ u x) a)/h := by
  have hs : HasFDerivAt (fun y : SpaceModel=>y+h • e) (ContinuousLinearMap.id ℝ SpaceModel) x :=
    (ContinuousLinearMap.id ℝ SpaceModel).hasFDerivAt.add_const _
  have h' := (hu'.hasFDerivAt.comp x hs).sub hu.hasFDerivAt
  have H := (h'.const_smul h⁻¹).fderiv
  have E : actualGraphDifferenceQuotient u e h=(fun y=>h⁻¹*(u (y+h • e)-u y)) := by
    funext y
    rw [actualGraphDifferenceQuotient,div_eq_mul_inv,mul_comm]
  change fderiv ℝ (fun y=>h⁻¹*(u (y+h • e)-u y)) x=_ at H
  rw [E,H]
  simp only [ContinuousLinearMap.comp_id,div_eq_mul_inv,smul_apply,
    sub_apply,smul_eq_mul,mul_comm]

theorem actualGraph_full_jet_secant
    (f : ActualGraphFullJet→ℝ) (J D : ActualGraphFullJet) (h : ℝ) (hh : h≠0)
    (hDiff : ∀ t∈Icc (0:ℝ) 1,DifferentiableAt ℝ f (actualGraphFullJetSegment J D h t))
    (hC : ContinuousOn (fun t=>fderiv ℝ f (actualGraphFullJetSegment J D h t)) (Icc (0:ℝ) 1)) :
    (f (J+h • D)-f J)/h=∫ t in (0:ℝ)..1,fderiv ℝ f (actualGraphFullJetSegment J D h t) D := by
  let γ := actualGraphFullJetSegment J D h
  let A : ℝ→L[ℝ]ActualGraphFullJet := (ContinuousLinearMap.id ℝ ℝ).smulRight (h • D)
  have hc : ContinuousOn (fun t=>fderiv ℝ f (γ t) D) (Icc (0:ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ ℝ D).continuous.comp_continuousOn hC
  have hSegment (t : ℝ) : HasDerivAt γ (h • D) t := by
    have hA : HasFDerivAt (fun s : ℝ=>A s) A t := A.hasFDerivAt
    have V := (hA.const_add J).hasDerivAt
    have hE : (fun s : ℝ=>J+A s)=γ := by
      funext s
      simp [A,γ,actualGraphFullJetSegment,smul_smul]
    have h₁ : A 1=h • D := by simp [A]
    change HasDerivAt (fun s : ℝ=>J+A s) (A 1) t at V
    rw [hE,h₁] at V
    exact V
  have hF (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (f ∘ γ) (h*fderiv ℝ f (γ t) D) t := by
    rw [uIcc_of_le zero_le_one] at ht
    simpa only [map_smul,smul_eq_mul] using (hDiff t ht).hasFDerivAt.comp_hasDerivAt t (hSegment t)
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((hc.intervalIntegrable_of_Icc zero_le_one).const_mul h)
  rw [Function.comp_apply,Function.comp_apply,intervalIntegral.integral_const_mul] at E
  have w₀ : γ 0=J := by simp [γ,actualGraphFullJetSegment]
  have w₁ : γ 1=J+h • D := by simp [γ,actualGraphFullJetSegment]
  rw [w₀,w₁] at E
  exact (div_eq_iff hh).mpr (E.symm.trans (mul_comm _ _))

theorem actualGraph_full_jet_secant_three_slots
    (f : ActualGraphFullJet→ℝ) (J : ActualGraphFullJet) (e q : SpaceModel) (w h : ℝ) (hh : h≠0)
    (hDiff : ∀ t∈Icc (0:ℝ) 1,DifferentiableAt ℝ f (actualGraphFullJetSegment J (e,w,q) h t))
    (hC : ContinuousOn (fun t=>fderiv ℝ f (actualGraphFullJetSegment J (e,w,q) h t)) (Icc (0:ℝ) 1)) :
    let D := fun t=>fderiv ℝ f (actualGraphFullJetSegment J (e,w,q) h t)
    (f (J+h • (e,w,q))-f J)/h=
       (∫ t in (0:ℝ)..1,D t (e,0,0))+w*(∫ t in (0:ℝ)..1,D t (0,1,0))+
       ∑ j : Ix3, (∫ t in (0:ℝ)..1,D t (0,0,endUnitAxis j))*q j := by
  intro D
  have part (p : ActualGraphFullJet) : IntervalIntegrable (fun t=>D t p) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ p).continuous.comp_continuousOn hC).intervalIntegrable_of_Icc zero_le_one
  have hJ : (e,w,q)=(e,0,0)+w • ((0,1,0):ActualGraphFullJet)+
      ∑ j : Ix3,q j • ((0,0,endUnitAxis j):ActualGraphFullJet) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext
      · simp [Prod.fst_sum,Prod.snd_sum]
      · simp [Prod.snd_sum,sum_smul_endUnitAxis]
  have hP (t : ℝ) : D t (e,w,q)=D t (e,0,0)+w*D t (0,1,0)+
      ∑ j : Ix3,D t (0,0,endUnitAxis j)*q j := by
    conv_lhs => rw [hJ,map_add,map_add,map_smul,map_sum]
    simp only [map_smul,smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have allI (s : Finset Ix3) : IntervalIntegrable (fun t=>∑ j∈s,D t (0,0,endUnitAxis j)*q j) volume 0 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using ((part (0,0,endUnitAxis a)).mul_const (q a)).add ih
  have hS (s : Finset Ix3) :
      (∫ t in (0:ℝ)..1,∑ j∈s,D t (0,0,endUnitAxis j)*q j)=
        ∑ j∈s,(∫ t in (0:ℝ)..1,D t (0,0,endUnitAxis j))*q j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have tI := allI s
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add ((part (0,0,endUnitAxis a)).mul_const _) tI,
        intervalIntegral.integral_mul_const,ih]
  have hI := allI Finset.univ
  rw [actualGraph_full_jet_secant f J (e,w,q) h hh hDiff hC]
  change (∫ t in (0:ℝ)..1,D t (e,w,q))=_
  simp_rw [hP]
  rw [intervalIntegral.integral_add ((part (e,0,0)).add ((part (0,1,0)).const_mul _)) hI,
    intervalIntegral.integral_add (part (e,0,0)) ((part (0,1,0)).const_mul _),
    intervalIntegral.integral_const_mul,hS Finset.univ]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_difference_quotient_same_gradient
#print axioms EMClassification.Tod4.actualGraph_full_jet_secant
#print axioms EMClassification.Tod4.actualGraph_full_jet_secant_three_slots