import integration_tod3.RestActualNativeQuadraticSourcesAllOrders
import integration_tod3.RestActualTrueAllOrderMassRate

/-! On an actual normalized physical slice, every Cartesian
derivative of the ordinary Laplacian is quadratically small.
The principal defect contributes (I-A)D²u, not a linear source. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_iterated_Cartesian_finite_sum_on_open
    {J : Type*} (S : Finset J) (U : Set SpaceModel) (O : IsOpen U)
    (f : J→SpaceModel→ℝ) (F : ∀ i∈S,ContDiffOn ℝ ∞ (f i) U) (ds : List Ix3) :
    EqOn (restTrueCartesianIterated ds (fun y=>∑ i∈S,f i y))
      (fun y=>∑ i∈S,restTrueCartesianIterated ds (f i) y) U := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h : restTrueCartesianIterated ds (fun _ : SpaceModel=>(0:ℝ))=(fun _=>0) := by
      induction ds with
      | nil => rfl
      | cons a ds ih =>
        simp only [restTrueCartesianIterated,ih]
        funext x
        unfold graphDir
        rw [(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv]
        rfl
    rw [h]
    exact fun _ _=>rfl
  | @insert i S hi ih =>
    have fs : ∀ k∈S,ContDiffOn ℝ ∞ (f k) U := fun j hj=>F j (Finset.mem_insert_of_mem hj)
    have H : ContDiffOn ℝ ∞ (fun y=>∑ j∈S,f j y) U := ContDiffOn.sum fs
    have e := rest_actual_repeated_Cartesian_add_open U O (f i) (fun y=>∑ j∈S,f j y)
      (F i (Finset.mem_insert_self _ _)) H ds
    intro x hx
    simp only [Finset.sum_insert hi]
    exact (e hx).trans (congrArg (fun y=>restTrueCartesianIterated ds (f i) x+y) (ih fs hx))

abbrev RestNativeTwice (I : Type*) := RestNativeAugmented (RestNativeAugmented I)

abbrev RestNativeOrdinarySourceTerms (I : Type*) :=
  Sum (Ix3×Ix3) (RestNativeJet I×RestNativeJet I)

def restNativeOrdinarySourceFactors {I : Type*} [Fintype I]
    (P : RestFiniteNativeSystem I) (i : I) (j : RestNativeOrdinarySourceTerms I) :
    ((RestNativeTwice I→ℝ)→ℝ)×((RestNativeTwice I→ℝ)→ℝ) :=
  let y := fun Z : RestNativeTwice I→ℝ=>restNativeAugmentReadOld (restNativeAugmentReadOld Z)
  j.elim (fun a=>
    (fun Z=>(if a.1=a.2 then 1 else 0)-P.principal (y Z) a.1 a.2,
     fun Z=>Z (.inr (a.1,.inr (a.2,i)))))
    (fun pq=>
    (fun Z=>P.source (y Z) i pq.1 pq.2*Z (.inl (.inr pq.1)),
     fun Z=>Z (.inl (.inr pq.2))))

theorem rest_actual_ordinary_source_factors_are_true_smooth_zero
    {I : Type*} [Fintype I] (P : RestFiniteNativeSystem I) (i : I) (j : RestNativeOrdinarySourceTerms I) :
    let (f,g) := restNativeOrdinarySourceFactors P i j
    ContDiffOn ℝ ∞ f P.augment.augment.domain ∧
      ContDiffOn ℝ ∞ g P.augment.augment.domain ∧ f 0=0 ∧ g 0=0 := by
  let Q := P.augment
  cases j with
  | inl ab =>
    let F := fun v=>P.principal v ab.1 ab.2
    have R := restNativeOldState_preserves_smooth Q.domain _ (restNativeOldState_preserves_smooth P.domain F
      (P.principalSmooth ab.1 ab.2))
    let e : (RestNativeTwice I→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj (.inr (ab.1,.inr (ab.2,i)))
    exact ⟨contDiffOn_const.sub R, e.contDiff.contDiffOn,sub_eq_zero.mpr (P.flatPrincipal ab.1 ab.2).symm,rfl⟩
  | inr pq =>
    let F := fun v=>P.source v i pq.1 pq.2
    have R := restNativeOldState_preserves_smooth Q.domain _ (restNativeOldState_preserves_smooth P.domain F
      (P.sourceSmooth i pq.1 pq.2))
    let e (p : RestNativeJet I) : (RestNativeTwice I→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj (.inl (.inr p))
    exact ⟨R.mul (e pq.1).contDiff.contDiffOn,(e pq.2).contDiff.contDiffOn,mul_zero _,rfl⟩

theorem rest_actual_ordinary_Laplacian_reads_actual_quadratic_factors
    {I : Type*} [Fintype I] {P : RestFiniteNativeSystem I} {U : Set SpaceModel} {u : I→SpaceModel→ℝ}
    (S : RestFiniteNativeSolution P U u) (i : I) (x : SpaceModel) (hx : x∈U) :
    let V := restNativeValue (restNativeAugment (restNativeAugment u)) x
    graphCoreLaplacian (u i) x=
      ∑ j : RestNativeOrdinarySourceTerms I,
        (restNativeOrdinarySourceFactors P i j).1 V*(restNativeOrdinarySourceFactors P i j).2 V := by
  classical
  let G := restNativeValue u x
  let b := fun a b=>graphCoreHessian (u i) x a b
  dsimp only
  rw [Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  change graphCoreLaplacian (u i) x=
    (∑ a : Ix3,∑ d : Ix3,((if a=d then 1 else 0)-P.principal G a d)*b a d)+
      ∑ p,∑ q,(P.source G i p q*restNativeFirst u p x)*restNativeFirst u q x
  have E : (∑ p,∑ q,(P.source G i p q*restNativeFirst u p x)*restNativeFirst u q x)=
      ∑ a : Ix3,∑ d : Ix3,P.principal G a d*b a d := (S.equation x hx i).symm
  rw [E]
  simp only [sub_mul,Finset.sum_sub_distrib,sub_add_cancel]
  unfold graphCoreLaplacian
  refine Finset.sum_congr rfl (fun a _=>?_ )
  simp only [ite_mul,one_mul,zero_mul]
  simp [b]

theorem rest_actual_normalized_ordinary_Laplacian_all_fixed_source_quadratic
    {I : Type*} [Fintype I] (P : RestFiniteNativeSystem I) (i : I) (ds : List Ix3) :
    ∃ ε>0,∃ K≥0,∀ (U : Set SpaceModel) (u : I→SpaceModel→ℝ),
      RestFiniteNativeSolution P U u→∀ x∈U,∀ (M : ℝ),0≤M→M≤ε→
      restActualCartesianArrayBound u x (ds.length+2) M→
      |restTrueCartesianIterated ds (graphCoreLaplacian (u i)) x|≤K*M^2 := by
  classical
  let J := RestNativeOrdinarySourceTerms I
  let A (j : J) := (restNativeOrdinarySourceFactors P i j).1
  let B (j : J) := (restNativeOrdinarySourceFactors P i j).2
  let Q := P.augment.augment
  have Pj (j : J) := rest_actual_ordinary_source_factors_are_true_smooth_zero P i j
  have E (j : J) := rest_actual_two_flat_zero_factor_spatial_derivative_product ds.reverse _ Q
    (A j) (B j) (Pj j).1 (Pj j).2.1 (Pj j).2.2.1 (Pj j).2.2.2
  choose e e0 K K0 H using E
  let T := 1+∑ j : J,(e j)⁻¹
  have T0 : 0<T := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun j _=>inv_nonneg.mpr (e0 j).le))
  let ε := T⁻¹
  have hε : 0<ε := inv_pos.mpr T0
  have sub (j : J) : ε≤e j := by
    have h : (e j)⁻¹≤∑ k : J,(e k)⁻¹ :=
      Finset.single_le_sum (fun k _=>inv_nonneg.mpr (e0 k).le) (Finset.mem_univ j)
    have b : (e j)⁻¹≤T := h.trans (by unfold T; linarith)
    have B := inv_le_inv₀ T0 (inv_pos.mpr (e0 j))
    simpa only [inv_inv] using B.mpr b
  refine ⟨ε,hε,∑ j,K j,Finset.sum_nonneg (fun j _=>K0 j),?_⟩
  intro U u S x hx M M0 Me W
  let v := restNativeAugment (restNativeAugment u)
  let z := restNativeValue v
  have vS : RestFiniteNativeSolution Q U v := S.augment.augment
  have vJ : restActualCartesianArrayBound v x ds.length M :=
    rest_actual_native_augment_reuses_one_more_true_Cartesian_jet _ x ds.length M
      (rest_actual_native_augment_reuses_one_more_true_Cartesian_jet _ x (ds.length+1) M W)
  have D (j : J) := H j U v vS x hx M M0 (Me.trans (sub j))
    (by simpa only [List.length_reverse] using vJ)
  simp only [rest_actual_native_inner_first_reads_reversed,List.reverse_reverse] at D
  let f (j : J) (x : SpaceModel) := A j (z x)*B j (z x)
  have sv : ContDiffOn ℝ ∞ z U := rest_actual_native_state_read_smooth_on U v vS.smooth
  have dom : MapsTo z U Q.domain := fun _ hy=>vS.sameValues _ hy
  have sf (j : J) : ContDiffOn ℝ ∞ (f j) U :=
    ((Pj j).1.comp sv dom).mul ((Pj j).2.1.comp sv dom)
  have Eq : EqOn (graphCoreLaplacian (u i)) (fun x=>∑ j,f j x) U :=
    fun y hy=>rest_actual_ordinary_Laplacian_reads_actual_quadratic_factors S i y hy
  rw [rest_actual_repeated_Cartesian_congr_open U S.openPhysical _ _ Eq ds hx,
    rest_actual_iterated_Cartesian_finite_sum_on_open Finset.univ U S.openPhysical f (fun j _=>sf j) ds hx]
  exact ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun j _=>D j))).trans_eq
    (by rw [Finset.sum_mul])

#print axioms rest_actual_iterated_Cartesian_finite_sum_on_open
#print axioms rest_actual_ordinary_Laplacian_reads_actual_quadratic_factors
#print axioms rest_actual_normalized_ordinary_Laplacian_all_fixed_source_quadratic
end
end EMClassification.Tod3.RestHarmonic
