import integration_tod3.SpinActualNativeAsymptoticConnection
import integration_tod3.SpinActualNativeConstantDiracPrice
import integration_tod3.SpinActualNativeGrowingTest

/-! Quantitative C30R distinguished test: a constant unit spinor in
the actual asymptotically Euclidean h-hat frame has source bounded
by the true first metric derivative. Thus the original conformal
test pays λ² times that derivative, rather than a guessed end rate. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_asymptotic_spin_connection_price
    {I : Type*} {l : Filter I} (h : SpatialCov2) (p : I→SpaceModel)
    (near : Tendsto (fun k i j=>h (p k) i j) l (𝓝 actualSpinIdentitySlots))
    (hd : ∀ k,DifferentiableAt ℝ (fun y a b=>h y a b) (p k))
    (sy : ∀ y i j,h y i j=h y j i)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v) :
    ∃ C>0, ∀ᶠ k in l, (∀ i,Real.sqrt (dot (actualNativeSpinFrameRow h (p k) i)
      (actualNativeSpinFrameRow h (p k) i))≤4) ∧
      ∀ i j,|actualNativeSpinFrameGamma h (p k) i j|≤C*actualNativeMetricAxisJetCost h (p k) := by
  classical
  choose c cp Q using (fun a b : Ix3=>actual_native_asymptotic_coframe_derivative h p near hd a b)
  let C : ℝ := ∑ a : Ix3,∑ b : Ix3,c a b
  have Cle (a b : Ix3) : c a b≤C :=
    (Finset.single_le_sum (fun j _=>(cp a j).le) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun s _=>(cp j s).le)) (Finset.mem_univ a))
  have C₀ : 0<C := (cp 0 0).trans_le (Cle 0 0)
  have Qs := Filter.eventually_all.2 (fun a : Ix3=>Filter.eventually_all.2 (fun b : Ix3=>Q a b))
  refine ⟨6*(324+C),by positivity,?_⟩
  filter_upwards [actual_native_asymptotic_frame_values h p near,Qs] with k B dP
  let x := p k
  let D := actualNativeMetricAxisJetCost h x
  let P := actualSpinCoframe (h x)
  let F := actualSpinFrame (h x)
  have D₀ : 0≤D := Finset.sum_nonneg (fun i _=>norm_nonneg _)
  have P₂ (a b : Ix3) : |P a b|≤2 := (B a b).1
  have F₂ (a b : Ix3) : |F a b|≤2 := (B a b).2
  have inv (a b : Ix3) : |((h x)⁻¹) a b|≤12 := by
    rw [actual_native_spin_h_inverse_same_frame (h x) (sy x) (po x)]
    have T (i j : Ix3) : |F.transpose i j|≤2 := F₂ j i
    exact (actual_spin_matrix_product_slot_bound F F.transpose 2 2 (by norm_num) F₂ T a b).trans
      (by norm_num)
  have Γ (i a b : Ix3) : |actualNativeSpinGamma h i x a b|≤54*D := by
    have T := actual_spin_Gamma_from_metric_axis_price h x 12 D (by norm_num) inv
      (fun i a b=>actual_native_metric_axis_slot_bounded h x i a b (hd k)) i a b
    convert T using 1
    ring
  have d (i a b : Ix3) :
      |actualNativeSpinPartialMatrix (fun y=>actualSpinCoframe (h y)) i x a b|≤C*D := by
    have E : ‖fderiv ℝ (fun y a b=>h y a b) x (endUnitAxis i)‖≤D :=
      Finset.single_le_sum (f:=fun j : Ix3=>‖fderiv ℝ (fun y a b=>h y a b) x (endUnitAxis j)‖)
        (fun j _=>norm_nonneg _) (Finset.mem_univ i)
    exact (dP a b i).trans (mul_le_mul (Cle a b) E (norm_nonneg _) C₀.le)
  have A (i a b : Ix3) : |actualNativeSpinConnection h i x a b|≤(6*(324+C))*D := by
    let M := P*actualNativeSpinGamma h i x-
      actualNativeSpinPartialMatrix (fun y=>actualSpinCoframe (h y)) i x
    have Mbd (a b : Ix3) : |M a b|≤(324+C)*D := by
      have q := actual_spin_matrix_product_slot_bound P (actualNativeSpinGamma h i x) 2 (54*D)
        (by norm_num) P₂ (Γ i) a b
      have E := abs_add_le ((P*actualNativeSpinGamma h i x) a b)
        (-(actualNativeSpinPartialMatrix (fun y=>actualSpinCoframe (h y)) i x a b))
      rw [←sub_eq_add_neg,abs_neg] at E
      change |M a b|≤_ at E
      exact E.trans (by linarith only [q,d i a b])
    have E := actual_spin_matrix_product_slot_bound M F ((324+C)*D) 2
      (mul_nonneg (by positivity) D₀) Mbd F₂ a b
    change |(M*F) a b|≤_
    convert E using 1
    ring
  constructor
  · intro i
    have J (a : Ix3) : |F i a|≤2 := F₂ i a
    change Real.sqrt (dot (fun a=>F i a) (fun a=>F i a))≤4
    have L (a : Ix3) : (F i a)^2≤4 := by
      rw [←sq_abs]
      nlinarith only [J a,abs_nonneg (F i a),mul_nonneg
        (sub_nonneg.mpr (J a)) (add_nonneg (by norm_num : (0:ℝ)≤2) (abs_nonneg (F i a)))]
    rw [Real.sqrt_le_iff]
    unfold dot
    constructor
    · norm_num
    · nlinarith only [L 0,L 1,L 2]
  · intro i j
    fin_cases j
    · exact A i 1 0
    · exact A i 2 0
    · exact A i 2 1

theorem actual_native_asymptotic_unit_Dirac_price
    {I : Type*} {l : Filter I} (h : SpatialCov2) (p : I→SpaceModel)
    (near : Tendsto (fun k i j=>h (p k) i j) l (𝓝 actualSpinIdentitySlots))
    (hd : ∀ k,DifferentiableAt ℝ (fun y a b=>h y a b) (p k))
    (sy : ∀ y i j,h y i j=h y j i)
    (po : ∀ y (v : Tangent),v≠0→0<spinPhysicalQuadratic (h y) v) :
    ∃ C>0, ∀ᶠ k in l,actualSpinFiberNorm (actualNativeCovariantDirac h
      (fun _=>actualNativeDistinguishedUnitSpin) (p k))≤C*actualNativeMetricAxisJetCost h (p k) := by
  obtain ⟨C,Cp,G⟩ := actual_native_asymptotic_spin_connection_price h p near hd sy po
  refine ⟨18*C,by positivity,?_⟩
  filter_upwards [G] with k Q
  have one : actualSpinFiberNorm actualNativeDistinguishedUnitSpin=1 := by
    simp [actualSpinFiberNorm,actualNativeDistinguishedUnitSpin,sqSpin,hRe]
  have E := actual_native_constant_Dirac_frame_price h (p k)
    actualNativeDistinguishedUnitSpin 4 (C*actualNativeMetricAxisJetCost h (p k)) (by norm_num) Q.1 Q.2
  rw [one,mul_one] at E
  convert E using 1
  ring

#print axioms actual_native_asymptotic_spin_connection_price
#print axioms actual_native_asymptotic_unit_Dirac_price
end
end EMClassification.Tod3.SpinClifford
