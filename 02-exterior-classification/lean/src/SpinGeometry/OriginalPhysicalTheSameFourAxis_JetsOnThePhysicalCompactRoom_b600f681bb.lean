import TOD4_TOD5_GRAPH_ACTUAL_FIXED_SMOOTH_FACTORS_PRESERVE_EVERY_TRUE_SCALED_GAUSSIAN_WORD_AT_LINEAR_ORDER_R3
import integration_tod3.StationaryActualTimeChartBasis

/-! The coordinate word estimates of the actual four-axis ambient
field are also estimates for its true first and second Fréchet
derivatives. The limiting field is bounded on the same compact
physical room, and the real four-axis expansion gives both operator
norms without an extra regularity assumption. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 WedgeEdge StationaryRicci ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "X" => SpaceTimeModel

private theorem the_same_four_original_columns_control_the_native_operator_norm
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X→L[ℝ]Z) (B : ℝ) (Bn : 0≤B) (cols : ∀i : Ix4,‖L (eAxis i)‖≤B) :
    ‖L‖≤4*B := by
  apply L.opNorm_le_bound (by positivity)
  intro u
  calc
    ‖L u‖=‖∑i : Ix4,u i • L (eAxis i)‖ := by
      simp only [←map_smul,←map_sum,sum_smul_eAxis]
    _≤∑i : Ix4,‖u i • L (eAxis i)‖ := norm_sum_le _ _
    _≤∑_i : Ix4,‖u‖*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le (p:=2) u i) (cols i) (norm_nonneg _) (norm_nonneg _)
    _=(4*B)*‖u‖ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring

theorem the_actual_ordinary_two_words_are_the_same_written_second_derivative_evaluated_on_its_original_axes
    (f : X→ℝ) (x : X) (c : DifferentiableAt ℝ (fderiv ℝ f) x) (i j : Ix4) :
    gncActualOrdinaryWord [i,j] f x=(fderiv ℝ (fderiv ℝ f) x (eAxis i)) (eAxis j) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (eAxis j)
  change fderiv ℝ (L ∘ fderiv ℝ f) x (eAxis i)=_
  rw [(L.hasFDerivAt.comp x c.hasFDerivAt).fderiv]
  rfl

theorem the_actual_same_native_word_zeroth_first_and_second_prices_bound_the_true_two_frechet_jets
    (f : X→ℝ) (x : X) (c : DifferentiableAt ℝ (fderiv ℝ f) x)
    (B : ℝ) (Bn : 0≤B)
    (value : |gncActualOrdinaryWord [] f x|≤B)
    (first : ∀i,|gncActualOrdinaryWord [i] f x|≤B)
    (second : ∀i j,|gncActualOrdinaryWord [i,j] f x|≤B) :
    |f x|≤16*B ∧ ‖fderiv ℝ f x‖≤16*B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖≤16*B := by
  have fval : |f x|≤B := value
  have ffirst : ∀i : Ix4,‖fderiv ℝ f x (eAxis i)‖≤B := by
    intro i
    rw [Real.norm_eq_abs]
    exact first i
  have fsecond (i : Ix4) : ‖fderiv ℝ (fderiv ℝ f) x (eAxis i)‖≤4*B := by
    apply the_same_four_original_columns_control_the_native_operator_norm _ _ Bn
    intro j
    rw [Real.norm_eq_abs,←the_actual_ordinary_two_words_are_the_same_written_second_derivative_evaluated_on_its_original_axes f x c i j]
    exact second i j
  have b0 : B≤16*B := by linarith
  have b1 : 4*B≤16*B := by linarith
  have b2 : 4*(4*B)=16*B := by ring
  exact ⟨fval.trans b0,(the_same_four_original_columns_control_the_native_operator_norm _ _ Bn ffirst).trans b1,
    (the_same_four_original_columns_control_the_native_operator_norm _ _ (by positivity) fsecond).trans_eq b2⟩

theorem the_same_compact_word_errors_and_the_true_limiting_field_pay_uniform_ambient_two_frechet_jets
    {I : Type*} (K : Set X) (Kc : IsCompact K)
    (f : I→X→ℝ) (h : X→ℝ)
    (O : I→Set X) (oo : ∀n,IsOpen (O n)) (ko : ∀n,K⊆O n) (fs : ∀n,ContDiffOn ℝ ∞ (f n) (O n))
    (U : Set X) (uo : IsOpen U) (ku : K⊆U) (hs : ContDiffOn ℝ ∞ h U)
    (ε : I→ℝ) (small : ∀n,ε n≤1)
    (err : ∀ l : List Ix4,∃C≥0,∀n,∀x∈K,|gncActualOrdinaryWord l (f n) x-gncActualOrdinaryWord l h x|≤C*ε n) :
    ∃B≥0,∀n,∀x∈K,|f n x|≤B ∧ ‖fderiv ℝ (f n) x‖≤B ∧ ‖fderiv ℝ (fderiv ℝ (f n)) x‖≤B := by
  classical
  have slot (l : List Ix4) : ∃B≥0,∀n,∀x∈K,|gncActualOrdinaryWord l (f n) x|≤B := by
    have ch := (actualNH_native_word_is_smooth_on_the_same_open_room U uo h hs l).continuousOn.abs.mono ku
    obtain ⟨H,hB⟩ := (Kc.image_of_continuousOn ch).bddAbove
    obtain ⟨C,Cn,hard⟩ := err l
    let B := max 0 H+C
    refine ⟨B,add_nonneg (le_max_left _ _) Cn,?_⟩
    intro n x hx
    have Hx : |gncActualOrdinaryWord l h x|≤H := hB ⟨x,hx,rfl⟩
    have εC : C*ε n≤C := by simpa using (mul_le_mul_of_nonneg_left (small n) Cn)
    calc
      _=|(gncActualOrdinaryWord l (f n) x-gncActualOrdinaryWord l h x)+gncActualOrdinaryWord l h x| := by rw [sub_add_cancel]
      _≤C*ε n+H := (abs_add_le _ _).trans (add_le_add (hard n x hx) Hx)
      _≤B := by dsimp only [B];linarith only [εC,le_max_right (0:ℝ) H]
  choose B Bn bound using slot
  let M := B []+(∑i : Ix4,B [i])+(∑i : Ix4,∑j : Ix4,B [i,j])
  have u₁ : 0≤∑i : Ix4,B [i] := Finset.sum_nonneg (fun i _=>Bn [i])
  have u₂ : 0≤∑i : Ix4,∑j : Ix4,B [i,j] :=
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>Bn [i,j]))
  have Mp : 0≤M := add_nonneg (add_nonneg (Bn []) u₁) u₂
  have b₀ : B []≤M := (le_add_of_nonneg_right u₁).trans (le_add_of_nonneg_right u₂)
  have b₁ (i : Ix4) : B [i]≤M := by
    have e : B [i]≤∑j : Ix4,B [j] :=
      Finset.single_le_sum (f:=fun j : Ix4=>B [j]) (fun j _=>Bn [j]) (Finset.mem_univ i)
    exact e.trans ((le_add_of_nonneg_left (Bn [])).trans (le_add_of_nonneg_right u₂))
  have b₂ (i j : Ix4) : B [i,j]≤M := by
    have a : B [i,j]≤∑k : Ix4,B [i,k] :=
      Finset.single_le_sum (f:=fun k : Ix4=>B [i,k]) (fun k _=>Bn [i,k]) (Finset.mem_univ j)
    have b : (∑k : Ix4,B [i,k])≤∑u : Ix4,∑k : Ix4,B [u,k] :=
      Finset.single_le_sum (f:=fun u : Ix4=>∑k : Ix4,B [u,k]) (fun u _=>Finset.sum_nonneg (fun k _=>Bn [u,k])) (Finset.mem_univ i)
    exact a.trans (b.trans (le_add_of_nonneg_left (add_nonneg (Bn []) u₁)))
  refine ⟨16*M,by positivity,?_⟩
  intro n x hx
  have s : ContDiffOn ℝ ∞ (fderiv ℝ (f n)) (O n) :=
    (fs n).fderiv_of_isOpen (oo n) (by simp)
  have v := (s.contDiffAt ((oo n).mem_nhds (ko n hx))).differentiableAt (by simp)
  exact the_actual_same_native_word_zeroth_first_and_second_prices_bound_the_true_two_frechet_jets
    (f n) x v M Mp ((bound [] n x hx).trans b₀)
    (fun i=>(bound [i] n x hx).trans (b₁ i)) (fun i j=>(bound [i,j] n x hx).trans (b₂ i j))

#print axioms the_same_compact_word_errors_and_the_true_limiting_field_pay_uniform_ambient_two_frechet_jets
end
end EMClassification.Tod3.C30RSeatFlux
