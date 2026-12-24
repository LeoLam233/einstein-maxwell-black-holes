import C30RTod5TheOriginalFourOrdinaryCoordinateWordsThroughOrderTwoPayTheActualFullScalarFrechetDerivativeOperatorOnTheSamePhysicalRoom

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Code" => (Option (Sum Ix4 (Ix4×Ix4)))

def c30rTod5TruePhysicalCoordinateTwoWord (c:Code)(f:E→ℝ)(z:E):ℝ:=
  match c with
  | none=>f z
  | some (Sum.inl i)=>fderiv ℝ f z (eAxis i)
  | some (Sum.inr (i,j))=>fderiv ℝ (fun x=>fderiv ℝ f x (eAxis i)) z (eAxis j)

private theorem tod5_the_original_two_coordinate_words_of_one_smooth_physical_function_are_continuous_on_the_same_open_receiver
    (U:Set E)(Uo:IsOpen U)(f:E→ℝ)(fs:ContDiffOn ℝ ∞ f U)(c:Code):
    ContinuousOn (c30rTod5TruePhysicalCoordinateTwoWord c f) U:=by
  have d(i:Ix4):ContDiffOn ℝ ∞ (fun z=>fderiv ℝ f z (eAxis i)) U:=
    (fs.fderiv_of_isOpen Uo (m:=∞) (by simp)).clm_apply contDiffOn_const
  rcases c with _|a
  · exact fs.continuousOn
  rcases a with i|⟨i,j⟩
  · exact (d i).continuousOn
  · exact (((d i).fderiv_of_isOpen Uo (m:=∞) (by simp)).clm_apply contDiffOn_const).continuousOn

/-- On the true compact physical receiving set, the rate on each
native coordinate word bounds the *entire* metric two-jet. The
limit's own two-jet stays bounded on that compact set. Smoothness
in the family index or extension through zero scale is not used. -/
theorem c30rTod5_true_linear_metric_coordinate_word_errors_supply_one_uniform_frechet_two_jet_on_the_same_original_compact_room
    (G:ℝ→Cov2)(g₀:Cov2)(U K:Set E)(Uo:IsOpen U)(Kc:IsCompact K)(KU:K⊆U)
    (η:ℝ)(ηp:0<η)
    (gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g₀ z i j) U)
    (Gsm:∀ε∈Ioo (0:ℝ) η,∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε z i j) U)
    (price:∀i j:Ix4,∀a:Code,∃C≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,
      |c30rTod5TruePhysicalCoordinateTwoWord a (fun x=>G ε x i j) z-
        c30rTod5TruePhysicalCoordinateTwoWord a (fun x=>g₀ x i j) z|≤C*ε):
    ∃B≥0,∀ε∈Ioo (0:ℝ) (min η 1),∀i j:Ix4,∀n:ℕ,n≤2→∀z∈K,
      ‖iteratedFDeriv ℝ n (fun x=>G ε x i j) z‖≤B:=by
  classical
  let J:=Ix4×Ix4×Code
  let D:(ℝ→Cov2)→J→ℝ→E→ℝ:=fun B p t=>
    c30rTod5TruePhysicalCoordinateTwoWord p.2.2 (fun x=>B t x p.1 p.2.1)
  let f:J→E→ℝ:=fun p=>c30rTod5TruePhysicalCoordinateTwoWord p.2.2 (fun x=>g₀ x p.1 p.2.1)
  have hc(p:J):∃C≥0,∀z∈K,|f p z|≤C:=by
    have ft:ContinuousOn (f p) K:=
      (tod5_the_original_two_coordinate_words_of_one_smooth_physical_function_are_continuous_on_the_same_open_receiver
        U Uo _ (gs p.1 p.2.1) p.2.2).mono KU
    obtain ⟨b,hb⟩:=Kc.bddAbove_image (ft.abs)
    exact ⟨max b 0,le_max_right _ _,fun z hz=>
      (hb (mem_image_of_mem _ hz)).trans (le_max_left _ _)⟩
  choose L L0 lprice using hc
  have err(p:J):∃C≥0,∀ε∈Ioo (0:ℝ) η,∀z∈K,|D G p ε z-f p z|≤C*ε:=
    price p.1 p.2.1 p.2.2
  choose C C0 rates using err
  let B:ℝ:=∑p:J,(C p+L p)
  have B0:0≤B:=Finset.sum_nonneg (fun p _=>add_nonneg (C0 p) (L0 p))
  refine ⟨16*B,mul_nonneg (by norm_num) B0,?_⟩
  intro ε ep i j n nn z zk
  have eη:ε∈Ioo (0:ℝ) η:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
  have e₁:ε≤1:=(ep.2.trans_le (min_le_right _ _)).le
  have bound(a:Code):|c30rTod5TruePhysicalCoordinateTwoWord a (fun x=>G ε x i j) z|≤B:=by
    let p:J:=(i,j,a)
    change |D G p ε z|≤B
    calc
      _=|(D G p ε z-f p z)+f p z|:=by rw [sub_add_cancel]
      _≤|D G p ε z-f p z|+|f p z|:=abs_add_le _ _
      _≤C p*ε+L p:=add_le_add (rates p ε eη z zk) (lprice p z zk)
      _≤C p+L p:=add_le_add ((mul_le_mul_of_nonneg_left e₁ (C0 p)).trans_eq (mul_one _)) le_rfl
      _≤B:=Finset.single_le_sum (fun q _=>add_nonneg (C0 q) (L0 q)) (Finset.mem_univ p)
  exact c30rTod5_actual_ordinary_scalar_coordinate_words_up_to_two_control_every_frechet_operator_at_the_same_event
    _ z B B0 ((Gsm ε eη i j).contDiffAt (Uo.mem_nhds (KU zk)))
    (bound none) (fun i=>bound (some (Sum.inl i))) (fun i j=>bound (some (Sum.inr (i,j)))) n nn

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_true_linear_metric_coordinate_word_errors_supply_one_uniform_frechet_two_jet_on_the_same_original_compact_room
