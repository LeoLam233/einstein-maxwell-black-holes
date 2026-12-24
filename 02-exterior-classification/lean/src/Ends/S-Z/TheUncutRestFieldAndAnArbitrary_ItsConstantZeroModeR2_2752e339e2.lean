import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_GRADED_SUM_AND_RATE_WEAKENING_R3
import C30RSeatEndsOneActualFiniteHarmonicFieldBookPaysUniformFrechetPricesForEveryPhysicalEndParameterAndEveryCartesianWordInOneExterior

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Tod4 Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def actualAFParameterBook {I:Type*} (s:ℝ) (h:I→ℝ) : Option I→ℝ
  | none=>s
  | some i=>h i

private theorem constant_original_spatial_word (l:List Ix3) (s:ℝ) :
    restTrueCartesianIterated l (fun _:SpaceModel=>s) = fun _=>if l=[] then s else 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [restTrueCartesianIterated,ih]
    funext x
    simp [graphDir]

theorem the_same_true_AF_state_reaches_zero_with_one_inverse_radius_while_its_frozen_parameter_and_all_positive_spatial_jets_have_their_own_uniform_prices
    {I:Type*}[Fintype I] (f:SpaceModel→I→ℝ) (S:ℝ) (c:ContDiffOn ℝ ∞ f (restActualExteriorOpen S))
    (word:∀i,actualOuterAllCartesianWeightedRates (fun x=>f x i) 1 actualOuterPureWeight) (N:ℕ):
    let P:=fun (s:ℝ) (x:SpaceModel)=>actualAFParameterBook s (f x)
    (∀s,ContDiffOn ℝ ∞ (P s) (restActualExteriorOpen S)) ∧
    ∃R≥S,1≤R ∧ ∃A≥1,∀x:SpaceModel,R<‖x‖→
      ‖f x‖≤A/‖x‖ ∧ ∀s:ℝ,∀j:ℕ,1≤j→j≤N→‖iteratedFDeriv ℝ j (P s) x‖≤A^j/‖x‖^(j+1) :=by
  classical
  intro P
  have sc(i:I):ContDiffOn ℝ ∞ (fun x=>f x i) (restActualExteriorOpen S):=
    (ContinuousLinearMap.proj i:(I→ℝ)→L[ℝ]ℝ).contDiff.comp_contDiffOn c
  have pc(s:ℝ):ContDiffOn ℝ ∞ (P s) (restActualExteriorOpen S):=by
    apply contDiffOn_pi.mpr
    intro i
    cases i with
    | none=>exact contDiffOn_const
    | some i=>exact sc i
  have words (i:Option I) (W:List Ix3) (le:1≤W.length) :
      ∃t≥1,∃a≥0,∀(b:ℝ)(x:SpaceModel),t<‖x‖→
        |restTrueCartesianIterated W (fun y=>P b y i) x|≤a*1/‖x‖^(W.length+1) :=by
    cases i with
    | none=>
      refine ⟨1,le_rfl,0,le_rfl,?_⟩
      intro b x _
      change |restTrueCartesianIterated W (fun _=>b) x|≤_
      rw [constant_original_spatial_word]
      have w:W≠[]:=by rintro rfl;contradiction
      simp [w]
    | some i=>
      obtain ⟨t,t1,a,ap,h⟩:=word i W
      exact ⟨t,t1,a,ap,fun _ x hx=>h x hx⟩
  obtain ⟨r,rs,r1,B,b1,bd⟩:=
    one_price_for_all_original_end_parameters_and_all_finitely_many_true_spatial_derivatives_of_the_same_written_slots
      P S 1 1 (fun _=>1) (fun _ _=>zero_le_one) pc words N
  choose t ht a ha prices using fun i=>word i []
  let R:=max 1 r+∑i:I,t i
  let A:=B+∑i:I,a i
  have t0(i:I):0≤t i:=zero_le_one.trans (ht i)
  have a0:0≤∑i:I,a i:=Finset.sum_nonneg fun i _=>ha i
  have rr:r≤R:=(le_max_right _ _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>t0 i))
  have ba:B≤A:=le_add_of_nonneg_right a0
  have A1:=b1.trans ba
  refine ⟨pc,R,rs.trans rr,r1.trans rr,A,A1,?_⟩
  intro x hx
  have xp:0<‖x‖:=zero_lt_one.trans_le (r1.trans (rr.trans hx.le))
  constructor
  · apply (pi_norm_le_iff_of_nonneg (div_nonneg (zero_le_one.trans A1) xp.le)).mpr
    intro i
    have tr:t i≤R:=(Finset.single_le_sum (fun j _=>t0 j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (zero_le_one.trans (le_max_left _ _)))
    have ab:a i≤A:=(Finset.single_le_sum (fun j _=>ha j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (zero_le_one.trans b1))
    have h:=prices i x (tr.trans_lt hx)
    change |f x i|≤a i*1/‖x‖^(0+1) at h
    simpa [Real.norm_eq_abs] using (show |f x i|≤A/‖x‖ from (by simpa using h : |f x i|≤a i/‖x‖).trans (div_le_div_of_nonneg_right ab xp.le))
  · intro s j pos jn
    have aj:A≤A^j:=by simpa using (pow_le_pow_right₀ A1 pos)
    have h:=bd s x (rr.trans_lt hx) j pos jn
    simpa only [mul_one] using h.trans (by rw [mul_one];exact div_le_div_of_nonneg_right (ba.trans aj) (pow_nonneg xp.le _))

#print axioms the_same_true_AF_state_reaches_zero_with_one_inverse_radius_while_its_frozen_parameter_and_all_positive_spatial_jets_have_their_own_uniform_prices
end
end EMClassification.C30RSeatEnds
