import C30RSeatEndsTheFixedAnnularEndErrorKeepsAllItsGenuineLinearNativeJetsUnderAChangingCompactAngularPhaseWithoutTakingAnyDerivativeInTheDilationParameterR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix WedgeEdge Tod4 Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
local notation "X₄" => SpaceTimeModel

/-- Compactness bounds all four true moving Jacobian columns and their words
for a smooth family; the real parameter need only take its values in J. -/
theorem the_true_four_spatial_chart_columns_of_a_compact_material_phase_family_have_uniform_native_words_at_every_actual_dilation
 (Ψ:ℝ×X₄→X₄)(O:Set (ℝ×X₄))(U K:Set X₄)(J:Set ℝ)(oo:IsOpen O)(uo:IsOpen U)(ku:K⊆U)
 (jc:IsCompact J)(kc:IsCompact K)(ju:J×ˢU⊆O)(smooth:ContDiffOn ℝ ∞ Ψ O)
 (f:ℝ→ℝ)(phase:∀ε∈Ioo (0:ℝ) 1,f ε∈J):
 let P:=fun ε:ℝ=>fun x:X₄=>Ψ (f ε,x)
 (∀ ε∈Ioo (0:ℝ) 1,ContDiffOn ℝ ∞ (P ε) U) ∧
 ∀i j:Ix4,ActualNHPricedNativeWordError K (fun _=>1) (fun ε=>actualNHNativeTransitionColumn (P ε) i j):=by
 intro P
 have D(ε:ℝ)(ep:ε∈Ioo (0:ℝ) 1):ContDiffOn ℝ ∞ (P ε) U:=
   smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h=>ju ⟨phase ε ep,h⟩)
 refine ⟨D,?_⟩
 intro i j I
 let c:=fun q:ℝ×X₄=>axisRead j (Ψ q)
 have cs:ContDiffOn ℝ ∞ c O:=(axisRead j).contDiff.contDiffOn.comp smooth (fun _ _=>mem_univ _)
 have pr:=actualNH_compact_representatives_of_the_original_phase_family_pay_uniform_native_words O oo J K jc kc (fun q h=>ju ⟨h.1,ku h.2⟩) c cs f phase
 obtain ⟨A,Ap,ar⟩:=pr (I++[i])
 refine ⟨A,Ap,?_⟩
 intro ε ep z hz
 have eq:EqOn (actualNHNativeTransitionColumn (P ε) i j) (gncActualOrdinaryWord [i] (fun y=>c (f ε,y))) U:=by
   intro y hy
   have df:=((D ε ep).contDiffAt (uo.mem_nhds hy)).differentiableAt (by simp)
   have dc:HasFDerivAt (fun w:X₄=>c (f ε,w)) ((axisRead j).comp (fderiv ℝ (P ε) y)) y:=(axisRead j).hasFDerivAt.comp y df.hasFDerivAt
   change axisRead j (fderiv ℝ (P ε) y (eAxis i))=fderiv ℝ (fun w:X₄=>c (f ε,w)) y (eAxis i)
   rw [dc.fderiv];rfl
 rw [actualNH_native_word_agrees_on_the_same_open_room U uo I _ _ eq (ku hz),←actualNH_native_word_compose_append]
 exact ar ε ep z hz

/-- Physical covariant two-tensors pay for the changing true chart as
well: every term in every differentiated metric or Maxwell slot continues
to be bounded by a constant times the original dilation parameter. -/
theorem the_true_covariant_metric_or_faraday_tensor_on_a_rescaled_material_annulus_keeps_linear_error_in_every_jet_under_a_compactly_parameterized_angular_recut
 (Ψ:ℝ×X₄→X₄)(O:Set (ℝ×X₄))(U V K L:Set X₄)(J:Set ℝ)(OO:IsOpen O)(UO:IsOpen U)(VO:IsOpen V)(KU:K⊆U)
 (JC:IsCompact J)(KC:IsCompact K)(JU:J×ˢU⊆O)(SP:ContDiffOn ℝ ∞ Ψ O)
 (f:ℝ→ℝ)(phase:∀ ε∈Ioo (0:ℝ) 1,f ε∈J)
 (PM:∀s∈J,MapsTo (fun z:X₄=>Ψ (s,z)) U V)(PK:∀s∈J,MapsTo (fun z:X₄=>Ψ (s,z)) K L)
 (g:ℝ→Cov2)(h:Cov2)(gS:∀i j ε,ε∈Ioo (0:ℝ) 1→ContDiffOn ℝ ∞ (fun z=>g ε z i j) V)
 (hS:∀i j,ContDiffOn ℝ ∞ (fun z=>h z i j) V)
 (R:∀i j,ActualNHLinearNativeWordError L (fun ε z=>g ε z i j-h z i j)):
 let P:=fun ε:ℝ=>fun x:X₄=>Ψ (f ε,x)
 ∀i j,ActualNHLinearNativeWordError K (fun ε z=>actualCoordinatePull (P ε) (g ε) z i j-actualCoordinatePull (P ε) h z i j):=by
  classical
  intro P i j I
  obtain ⟨PS,pr⟩:=the_true_four_spatial_chart_columns_of_a_compact_material_phase_family_have_uniform_native_words_at_every_actual_dilation Ψ O U K J OO UO KU JC KC JU SP f phase
  let C (i a:Ix4)(ε:ℝ):=actualNHNativeTransitionColumn (P ε) i a
  have CS (i a:Ix4)(ε:ℝ)(ep:ε∈Ioo (0:ℝ) 1):ContDiffOn ℝ ∞ (C i a ε) U:=
   actualNH_true_chart_transition_columns_are_smooth_in_their_own_open_scaled_room (P ε) U UO (PS ε ep) i a
  let A (b a : Ix4)(ε:ℝ):=C i a ε*C j b ε
  let D (b a : Ix4) (ε : ℝ) := fun z=>g ε z a b-h z a b
  let w (b a : Ix4) (ε : ℝ) := A b a ε*(D b a ε∘P ε)
  have AS (b a : Ix4)(ε:ℝ)(ep:ε∈Ioo (0:ℝ) 1) : ContDiffOn ℝ ∞ (A b a ε) U := (CS i a ε ep).mul (CS j b ε ep)
  have AR(b a:Ix4):ActualNHPricedNativeWordError K (fun _=>1) (A b a):=
    actualNH_multiplication_by_a_uniform_true_scaled_native_factor_preserves_the_same_original_error_weight U K UO KU (fun _=>1) (C i a) (C j b) (CS i a) (CS j b) (pr i a) (pr j b)
  have DS (b a : Ix4) (ε : ℝ) (ep : ε∈Ioo (0:ℝ) 1) : ContDiffOn ℝ ∞ (D b a ε) V :=
    (gS a b ε ep).sub (hS a b)
  have WS (b a : Ix4) (ε : ℝ) (ep : ε∈Ioo (0:ℝ) 1) : ContDiffOn ℝ ∞ (w b a ε) U :=
    (AS b a ε ep).mul ((DS b a ε ep).comp (PS ε ep) (PM _ (phase ε ep)))
  have each (b a : Ix4) := (the_same_linear_error_of_all_physical_gaussian_words_survives_uniform_material_angular_recuts_of_a_scaled_annulus
    P U V K L UO VO KU (fun ε ep=>PM _ (phase ε ep)) (fun ε ep=>PK _ (phase ε ep)) PS pr (A b a) (D b a) (AS b a) (AR b a) (DS b a) (R a b)) I
  choose K₀ C₀ price using each
  let B := ∑ b : Ix4,∑ a : Ix4,K₀ b a
  have B₀ : 0≤B := Finset.sum_nonneg (fun b _=>Finset.sum_nonneg (fun a _=>C₀ b a))
  refine ⟨B,B₀,?_⟩
  intro ε E x X
  let e := fun z=>actualCoordinatePull (P ε) (g ε) z i j-actualCoordinatePull (P ε) h z i j
  let d := fun z=>∑ b : Ix4,∑ a : Ix4,w b a ε z
  have same : EqOn e d U := by
    intro z Z
    have pD := (((PS ε E).contDiffAt (UO.mem_nhds Z)).differentiableAt (by simp))
    let J := actualChartJacobian (P ε) z
    have slot (a b : Ix4) : J a b=actualNHNativeTransitionColumn (P ε) b a z :=
      actual_axis_jacobian (P ε) z pD a b
    change (J.transpose*g ε (P ε z)*J) i j-(J.transpose*h (P ε z)*J) i j=_
    rw [←Matrix.sub_apply,←Matrix.sub_mul,←Matrix.mul_sub]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [slot a i,slot b j]
    change _=actualNHNativeTransitionColumn (P ε) i a z*actualNHNativeTransitionColumn (P ε) j b z*
      (g ε (P ε z) a b-h (P ε z) a b)
    ring
  have row (b : Ix4) : ContDiffOn ℝ ∞ (fun z=>∑ a : Ix4,w b a ε z) U := by
    have sum (Q : Finset Ix4) : ContDiffOn ℝ ∞ (fun z=>∑ a∈Q,w b a ε z) U := by
      induction Q using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)) (s:=U))
      | @insert a Q AQ ih =>
        simp only [Finset.sum_insert AQ]
        exact (WS b a ε E).add ih
    exact sum Finset.univ
  change |gncActualOrdinaryWord I e x|≤_
  rw [actualNH_native_word_agrees_on_the_same_open_room U UO I e d same (KU X)]
  change |gncActualOrdinaryWord I (fun z=>∑ b : Ix4,∑ a : Ix4,w b a ε z) x|≤_
  rw [actualNH_native_word_finite_sum_on_its_own_open_room U UO I Finset.univ _ (fun b _=>row b) (KU X)]
  have rowWord (b : Ix4) : gncActualOrdinaryWord I (fun z=>∑ a : Ix4,w b a ε z) x=
      ∑ a : Ix4,gncActualOrdinaryWord I (w b a ε) x :=
    actualNH_native_word_finite_sum_on_its_own_open_room U UO I Finset.univ (fun a=>w b a ε)
      (fun a _=>WS b a ε E) (KU X)
  simp only [rowWord]
  calc
    _≤∑ b : Ix4,|∑ a : Ix4,gncActualOrdinaryWord I (w b a ε) x| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ b : Ix4,∑ a : Ix4,K₀ b a*ε := Finset.sum_le_sum (fun b _=>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _=>price b a ε E x X)))
    _=B*ε := by simp only [B,Finset.sum_mul]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_covariant_metric_or_faraday_tensor_on_a_rescaled_material_annulus_keeps_linear_error_in_every_jet_under_a_compactly_parameterized_angular_recut
