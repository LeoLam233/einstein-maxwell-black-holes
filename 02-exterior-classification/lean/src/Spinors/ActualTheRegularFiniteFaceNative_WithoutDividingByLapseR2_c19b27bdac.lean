import integration_tod3.SpinActualTheTrueFiniteFaceNormalComesFromTheSameHorizontalRankGramAndARegularTimelikeAxisWithoutTheKillingClock

/-! In a genuine regular face chart with true rank metric g_b,
all ingredients for the original threshold t are smooth. Its
positive-side value is (4/5) (a/L) (−g_b(T,n_b))/(p+2).
It has zero trace on the actual tangent face without any
extension of the stationary flow clock or division by N. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000

theorem actual_native_the_true_regular_finite_face_normal_is_smooth_from_the_original_ambient_rank_Gram_and_its_tangent_columns
    (O : Set SpaceModel) (o : IsOpen O)
    (B : SpaceModel→ChartBilinear) (V : SpaceModel→Ix3→SpaceTimeModel) (K : SpaceModel→SpaceTimeModel)
    (Bs : ContDiffOn ℝ ∞ B O) (Vs : ∀ i,ContDiffOn ℝ ∞ (fun x=>V x i) O)
    (Ks : ContDiffOn ℝ ∞ K O)
    (sym : ∀ x∈O,∀ a b,B x a b=B x b a)
    (positive : ∀ x∈O,∀ a : Tangent,a≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram (B x) (V x)) a)
    (timelike : ∀ x∈O,B x (K x) (K x)<0) :
    ContDiffOn ℝ ∞ (fun x=>actualNativeFiniteFaceFutureNormal (B x) (V x) (K x)) O := by
  let h := fun x=>actualNativeFiniteFaceGram (B x) (V x)
  let w := fun x=>actualNativeFiniteFaceOrthogonalTimelikePart (B x) (V x) (K x)
  have hS (i j : Ix3) : ContDiffOn ℝ ∞ (fun x=>h x i j) O :=
    (Bs.clm_apply (Vs i)).clm_apply (Vs j)
  have qS (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>B x (K x) (V x i)) O :=
    (Bs.clm_apply Ks).clm_apply (Vs i)
  have det (x : SpaceModel) (hx : x∈O) : (h x).det≠0 :=
    isUnit_iff_ne_zero.mp (actual_native_spin_h_det_unit (h x)
      (fun i j=>sym x hx (V x i) (V x j)) (positive x hx))
  have inv (i j : Ix3) : ContDiffOn ℝ ∞ (fun x=>((h x)⁻¹ : SpinRealMatrix) i j) O :=
    actualMatrix_inverse_coefficient_contDiffOn O h hS det i j
  have ar (i : Ix3) : ContDiffOn ℝ ∞ (fun x=>actualNativeFiniteFaceTangentialCoefficient (B x) (V x) (K x) i) O := by
    change ContDiffOn ℝ ∞ (fun x=>((h x)⁻¹).mulVec (fun j=>B x (K x) (V x j)) i) O
    simp only [Matrix.mulVec_apply]
    exact ContDiffOn.sum (fun j _=>(inv i j).mul (qS j))
  have wS : ContDiffOn ℝ ∞ w O :=
    Ks.sub (ContDiffOn.sum (fun i _=>(ar i).smul (Vs i)))
  have cS : ContDiffOn ℝ ∞ (fun x=> -(B x (w x) (w x))) O :=
    ((Bs.clm_apply wS).clm_apply wS).neg
  have negate (x : SpaceModel) (hx : x∈O) : 0< -(B x (w x) (w x)) := by
    have P := (actual_native_finite_face_normal_from_its_true_rank_Gram_is_unit_future_and_has_zero_stationary_lapse_when_the_actual_T_is_tangent
      (B x) (V x) (K x) (sym x hx) (positive x hx) (timelike x hx)).1
    exact neg_pos.mpr (P.trans_lt (timelike x hx))
  have rS := cS.sqrt (fun x hx=>(negate x hx).ne')
  have invS : ContDiffOn ℝ ∞ (fun x=>(Real.sqrt (-(B x (w x) (w x))))⁻¹) O := by
    exact rS.inv (fun x hx=>(Real.sqrt_pos.2 (negate x hx)).ne')
  exact invS.smul wS

theorem actual_native_the_regular_compact_physical_face_threshold_is_its_own_smooth_signed_original_lapse_and_is_zero_on_the_true_seam
    (O : Set SpaceModel) (o : IsOpen O) (S : Set SpaceModel) (inc : S⊆O)
    (B : SpaceModel→ChartBilinear) (V : SpaceModel→Ix3→SpaceTimeModel)
    (K T : SpaceModel→SpaceTimeModel) (L a p : SpaceModel→ℝ)
    (Bs : ContDiffOn ℝ ∞ B O) (Vs : ∀ i,ContDiffOn ℝ ∞ (fun x=>V x i) O)
    (Ks : ContDiffOn ℝ ∞ K O) (Ts : ContDiffOn ℝ ∞ T O)
    (Ls : ContDiffOn ℝ ∞ L O) (as : ContDiffOn ℝ ∞ a O) (ps : ContDiffOn ℝ ∞ p O)
    (sym : ∀ x∈O,∀ v w,B x v w=B x w v)
    (positive : ∀ x∈O,∀ a : Tangent,a≠0→0<spinPhysicalQuadratic (actualNativeFiniteFaceGram (B x) (V x)) a)
    (timelike : ∀ x∈O,B x (K x) (K x)<0)
    (safeL : ∀ x∈O,L x≠0) (safep : ∀ x∈O,p x+2≠0)
    (tangent : ∀ x∈S,∃ a : Tangent,T x=∑ i : Ix3,a i • V x i) :
    let n := fun x=>actualNativeFiniteFaceFutureNormal (B x) (V x) (K x)
    let old := fun x=> -(B x (T x) (n x))
    let t := fun x=>(4/5:ℝ)*((a x/L x)*old x/(p x+2))
    ContDiffOn ℝ ∞ t O ∧ ∀ x∈S,t x=0 := by
  intro n old t
  have Ns : ContDiffOn ℝ ∞ n O :=
    actual_native_the_true_regular_finite_face_normal_is_smooth_from_the_original_ambient_rank_Gram_and_its_tangent_columns
      O o B V K Bs Vs Ks sym positive timelike
  have Os : ContDiffOn ℝ ∞ old O := ((Bs.clm_apply Ts).clm_apply Ns).neg
  refine ⟨contDiffOn_const.mul (((as.div Ls safeL).mul Os).div (ps.add contDiffOn_const) safep),?_⟩
  intro x hx
  obtain ⟨c,hc⟩ := tangent x hx
  have N := actual_native_finite_face_normal_from_its_true_rank_Gram_is_unit_future_and_has_zero_stationary_lapse_when_the_actual_T_is_tangent
     (B x) (V x) (K x) (sym x (inc hx)) (positive x (inc hx)) (timelike x (inc hx))
  have zero : old x=0 := N.2.2.2.2 (T x) c hc
  simp only [t,zero,mul_zero,zero_div]

#print axioms actual_native_the_true_regular_finite_face_normal_is_smooth_from_the_original_ambient_rank_Gram_and_its_tangent_columns
#print axioms actual_native_the_regular_compact_physical_face_threshold_is_its_own_smooth_signed_original_lapse_and_is_zero_on_the_true_seam
end
end EMClassification.Tod3.SpinEnd

