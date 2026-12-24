import C30RSeatEndsTheActualOriginalPartlyMissingTubeHasOneContinuouslyBalancedAllTimeNormalClockAndTheSameZeroTimeMaterialReferenceTogetherWithItsExhaustiveSmoothOriginalFiniteAxisRootsR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- The normalized legs are still the original legs.  The new balanced
diagonal is exhibited as two *specified* reciprocal original readings;
it is not spuriously identified with the previous diagonal event. -/
theorem the_angular_mean_of_the_same_real_stationary_gain_selects_a_uniform_balanced_tube_with_its_literal_original_material_readings_and_its_exponential_physical_action
    {C:Type*}[TopologicalSpace C][CompactSpace C](H:ClassificationInput (M:=M) (S:=S))(P:ℝ→C→C)
    (f:Ω×C→M)(g:ℝ→C→ℝ)(κ:ℝ)(w:C→ℝ)(wc:Continuous w)(ep:ℝ)(hp:0<ep)
    (inside:∀n:Ω,0<n.1→n.1<ep→0<n.2→n.2<ep→∀y,f (n,y)∈H.outside)
    (gp:∀s y,0<g s y)(law:∀s y,g s y*Real.exp (w (P s y)-w y)=Real.exp (κ*s))
    (action:∀s y,sameStationaryNormalFibre H.flow.eval P f s y (g s y)):
    let price:=fun y:C=>Real.exp (-w y)
    let G:=fun z:Ω×C=>f (trueNormalFibreMove (price z.2) z.1,z.2)
    ∃δ>0,(∀n:Ω,0<n.1→n.1<δ→0<n.2→n.2<δ→∀y,G (n,y)∈H.outside) ∧
      (∀s y,sameStationaryNormalFibre H.flow.eval P G s y (Real.exp (κ*s))) ∧
      ActualSameTimedDiagonalOrbitReference H P G (fun s _=>Real.exp (κ*s)) δ:=by
  intro price G
  have pp(y:C):0<price y:=Real.exp_pos _
  have c:Continuous (fun y:C=>price y+(price y)⁻¹):=by
    have a:Continuous price:=Real.continuous_exp.comp wc.neg
    exact a.add (a.inv₀ (fun y=>(pp y).ne'))
  obtain ⟨K,kb⟩:=(isCompact_range c).bddAbove
  let B:=max K 1
  have bp:0<B:=(zero_lt_one.trans_le (le_max_right K 1))
  have bound(y:C):price y+(price y)⁻¹≤B:=(kb (mem_range_self y)).trans (le_max_left _ _)
  let δ:=ep/B
  have dp:0<δ:=div_pos hp bp
  have stock:∀n:Ω,0<n.1→n.1<δ→0<n.2→n.2<δ→∀y,G (n,y)∈H.outside:=by
    intro n pos small pos' small' y
    have sc:0<(price y)⁻¹:=inv_pos.mpr (pp y)
    have one:price y≤B:=le_trans (le_add_of_nonneg_right sc.le) (bound y)
    have two:(price y)⁻¹≤B:=le_trans (le_add_of_nonneg_left (pp y).le) (bound y)
    have ac:price y*n.1<ep:=calc
      _ ≤ B*n.1:=mul_le_mul_of_nonneg_right one pos.le
      _ < ep :=by rw [mul_comm];exact (lt_div_iff₀ bp).mp small
    have bc:n.2/price y<ep:=by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left two pos'.le).trans_lt ((lt_div_iff₀ bp).mp small')
    exact inside _ (mul_pos (pp y) pos) ac (div_pos pos' (pp y)) bc y
  have priceeq(s:ℝ)(y:C):g s y*price y=price (P s y)*Real.exp (κ*s):=by
    rw [←law s y];dsimp only [price]
    rw [Real.exp_sub,Real.exp_neg,Real.exp_neg]
    field_simp [Real.exp_ne_zero] <;> ring
  have now(s:ℝ)(y:C):sameStationaryNormalFibre H.flow.eval P G s y (Real.exp (κ*s)):=by
    let m:=trueNormalFibreMove (price y)
    have ct:Continuous m:=by unfold m trueNormalFibreMove;fun_prop
    have z:m 0=0:=by simp [m,trueNormalFibreMove]
    have tr:Tendsto m (𝓝 (0:Ω)) (𝓝 0):=by simpa only [z] using (ct.tendsto (0:Ω))
    filter_upwards [tr.eventually (action s y)] with n old
    intro a b
    have eq:trueNormalFibreMove (g s y) (m n)=trueNormalFibreMove (price (P s y)) (trueNormalFibreMove (Real.exp (κ*s)) n):=by
      apply Prod.ext
      · change g s y*(price y*n.1)=price (P s y)*(Real.exp (κ*s)*n.1)
        rw [←mul_assoc,priceeq,mul_assoc]
      · change n.2/price y/g s y=n.2/Real.exp (κ*s)/price (P s y)
        rw [div_div,div_div,mul_comm (price y) (g s y),priceeq,mul_comm (price (P s y)) (Real.exp (κ*s))]
    exact (old (mul_pos (pp y) a) (div_pos b (pp y))).trans (congrArg (fun d:Ω=>f (d,P s y)) eq)
  exact ⟨δ,dp,stock,now,the_unchanged_zero_time_diagonal_of_the_original_four_dimensional_tube_and_its_true_clock_give_a_single_material_orbit_reference_on_every_actual_positive_radius_and_every_label H P G (fun s _=>Real.exp (κ*s)) δ stock now⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_angular_mean_of_the_same_real_stationary_gain_selects_a_uniform_balanced_tube_with_its_literal_original_material_readings_and_its_exponential_physical_action
