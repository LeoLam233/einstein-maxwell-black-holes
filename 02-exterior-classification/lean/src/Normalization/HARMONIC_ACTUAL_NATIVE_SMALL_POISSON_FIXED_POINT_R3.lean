import TOD2_NORM_HARMONIC_REST_NATIVE_PERTURBATION_COST_R2
import TOD2_NORM_WEIGHTED_HOLDER_SOURCE_FIXED_POINT
import TOD2_NORM_HARMONIC_ACTUAL_ANCHORED_SOURCE_LINEAR
import TOD2_NORM_HARMONIC_ACTUAL_ANCHORED_LOCAL_RIGHT_INVERSE_R7

/-! Consume a genuine same-source bounded anchored Poisson inverse.
The nonlinear-looking fixed point is on scalar sources. Exact
linearity of K is used only on the established weighted integral
class, and the native perturbation reads actual first/second jets. -/
namespace EMClassification
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def NormActualHarmonicAnchoredInversePrice (δ α C:ℝ) : Prop :=
  ∀ (f:SpaceModel→ℝ) (A:ℝ),0≤A→NormHarmonicSourcePrice (1+δ) α A f→
    let u := normActualHarmonicAnchoredNewton f
    ContDiff ℝ 2 u ∧ (∀x,graphNewtonScalarLaplace u x=f x) ∧
    (∀i:Ix3,NormHarmonicSourcePrice δ α (C*A) (graphDir (endUnitAxis i) u)) ∧
    ∀i j:Ix3,NormHarmonicSourcePrice (1+δ) α (C*A)
      (graphDir (endUnitAxis i) (graphDir (endUnitAxis j) u))

theorem norm_actual_harmonic_weighted_source_neg
    (f:SpaceModel→ℝ) (p α A:ℝ) (F:NormHarmonicSourcePrice p α A f) :
    NormHarmonicSourcePrice p α A (fun x=> -f x) := by
  refine ⟨fun x=>by simpa only [abs_neg] using F.1 x,?_⟩
  intro x y
  calc
    _=|-(f x-f y)| := by congr 1;ring
    _≤_ := by rw [abs_neg];exact F.2 x y

theorem norm_actual_graph_dir_sub_exact
    (u v:SpaceModel→ℝ) (x a:SpaceModel) (U:DifferentiableAt ℝ u x) (V:DifferentiableAt ℝ v x) :
    graphDir a (u-v) x=graphDir a u x-graphDir a v x := by
  unfold graphDir
  rw [(U.hasFDerivAt.sub V.hasFDerivAt).fderiv]
  rfl

theorem norm_actual_harmonic_perturbation_sub_C2_fields
    (a:SpaceModel→Matrix Ix3 Ix3 ℝ) (b:SpaceModel→Ix3→ℝ)
    (u v:SpaceModel→ℝ) (U:ContDiff ℝ 2 u) (V:ContDiff ℝ 2 v) :
    normOriginalHarmonicPerturbation a b (u-v)=
      normOriginalHarmonicPerturbation a b u-normOriginalHarmonicPerturbation a b v := by
  have E (i:Ix3) : graphDir (endUnitAxis i) (u-v)=
      graphDir (endUnitAxis i) u-graphDir (endUnitAxis i) v := by
    funext x
    exact norm_actual_graph_dir_sub_exact u v x (endUnitAxis i) (U.differentiable (by norm_num) x)
      (V.differentiable (by norm_num) x)
  have D (w:SpaceModel→ℝ) (W:ContDiff ℝ 2 w) (j:Ix3) :
      Differentiable ℝ (graphDir (endUnitAxis j) w) :=
    ((W.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have H (i j:Ix3) (x:SpaceModel) :
      graphDir (endUnitAxis i) (graphDir (endUnitAxis j) (u-v)) x=
      graphDir (endUnitAxis i) (graphDir (endUnitAxis j) u) x-
      graphDir (endUnitAxis i) (graphDir (endUnitAxis j) v) x := by
    rw [E j]
    exact norm_actual_graph_dir_sub_exact _ _ x _ (D u U j x) (D v V j x)
  funext x
  unfold normOriginalHarmonicPerturbation
  have F (ij:Ix3×Ix3) : a x ij.1 ij.2 *
        graphDir (endUnitAxis ij.1) (graphDir (endUnitAxis ij.2) (u-v)) x =
      a x ij.1 ij.2*graphDir (endUnitAxis ij.1) (graphDir (endUnitAxis ij.2) u) x -
      a x ij.1 ij.2*graphDir (endUnitAxis ij.1) (graphDir (endUnitAxis ij.2) v) x := by
    rw [H,mul_sub]
  simp_rw [F]
  simp only [Pi.sub_apply,E,mul_sub,Finset.sum_sub_distrib]
  ring

set_option maxHeartbeats 1100000 in
theorem norm_actual_harmonic_solve_native_small_Poisson_perturbation
    (a:SpaceModel→Matrix Ix3 Ix3 ℝ) (b:SpaceModel→Ix3→ℝ) (s:SpaceModel→ℝ)
    (δ α C ε A:ℝ) (δ0:0<δ) (δ1:δ<1) (α0:0<α) (C0:0≤C) (ε0:0≤ε) (A0:0≤A)
    (small:24*ε*C<1)
    (aa:∀i j:Ix3,NormHarmonicSourcePrice 0 α ε (fun x=>a x i j))
    (bb:∀i:Ix3,NormHarmonicSourcePrice 1 α ε (fun x=>b x i))
    (S:NormHarmonicSourcePrice (1+δ) α A s)
    (K:NormActualHarmonicAnchoredInversePrice δ α C) :
    ∃ f,NormHarmonicSourcePrice (1+δ) α (A/(1-24*ε*C)) f ∧
      let u := normActualHarmonicAnchoredNewton f
      ContDiff ℝ 2 u ∧ u 0=0 ∧
      ∀x,graphNewtonScalarLaplace u x+normOriginalHarmonicPerturbation a b u x=s x := by
  let q := 24*ε*C
  let T : (SpaceModel→ℝ)→SpaceModel→ℝ := fun f x=>s x-
    normOriginalHarmonicPerturbation a b (normActualHarmonicAnchoredNewton f) x
  have Q0 : 0≤q := by unfold q;positivity
  have w0 (x:SpaceModel) : 0≤normHarmonicPower (1+δ) x :=
    Real.rpow_nonneg (norm_harmonic_radius_positive x).le _
  have m0 (x y:SpaceModel) : 0≤normHarmonicPairPower (1+δ) α x y := by
    unfold normHarmonicPairPower
    exact mul_nonneg (Real.rpow_nonneg (le_min (norm_harmonic_radius_positive x).le (norm_harmonic_radius_positive y).le) _)
      (le_min zero_le_one (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (le_min (norm_harmonic_radius_positive x).le (norm_harmonic_radius_positive y).le)) _))
  have F0 : normActualHarmonicAnchoredNewton (0:SpaceModel→ℝ)=0 := by
    funext x
    simp [normActualHarmonicAnchoredNewton]
  have T0 : T 0=s := by
    funext x
    unfold T
    have Q (i:Ix3) : graphDir (endUnitAxis i) (0:SpaceModel→ℝ)=0 := by funext z;simp [graphDir]
    simp [F0,normOriginalHarmonicPerturbation,Q]
  have cost (f:SpaceModel→ℝ) (F:ℝ) (F0:0≤F) (H:NormHarmonicSourcePrice (1+δ) α F f) :
      NormHarmonicSourcePrice (1+δ) α (q*F)
        (normOriginalHarmonicPerturbation a b (normActualHarmonicAnchoredNewton f)) := by
    have B := K f F F0 H
    have U := norm_actual_harmonic_same_chart_perturbation_cost a b _ δ α ε (C*F)
      δ0.le ε0 (mul_nonneg C0 F0) aa bb B.2.2.1 B.2.2.2
    convert U using 1
    unfold q
    ring
  have keep (f:SpaceModel→ℝ) (H:∃ F≥0,NormHarmonicSourcePrice (1+δ) α F f) :
      ∃ F≥0,NormHarmonicSourcePrice (1+δ) α F (T f) := by
    obtain ⟨F,F0,HF⟩ := H
    refine ⟨A+q*F,add_nonneg A0 (mul_nonneg Q0 F0),?_⟩
    have V := norm_harmonic_weighted_source_add _ _ (1+δ) α A (q*F) S
      (norm_actual_harmonic_weighted_source_neg _ _ _ _ (cost f F F0 HF))
    exact V
  have contraction (f g:SpaceModel→ℝ) (FA GA H:ℝ) (H0:0≤H)
      (FP:NormHarmonicSourcePrice (1+δ) α FA f) (GP:NormHarmonicSourcePrice (1+δ) α GA g)
      (FG:NormHarmonicSourcePrice (1+δ) α H (f-g)) :
      NormHarmonicSourcePrice (1+δ) α (q*H) (T f-T g) := by
    have FA0 : 0≤FA := by
      have W := FP.1 (0:SpaceModel)
      have o : 0<normHarmonicPower (1+δ) (0:SpaceModel) :=
        Real.rpow_pos_of_pos (norm_harmonic_radius_positive _) _
      exact (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans W) o)
    have GA0 : 0≤GA := by
      have W := GP.1 (0:SpaceModel)
      have o : 0<normHarmonicPower (1+δ) (0:SpaceModel) :=
        Real.rpow_pos_of_pos (norm_harmonic_radius_positive _) _
      exact (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans W) o)
    have lin := norm_actual_harmonic_weighted_anchor_sub_same_integral f g δ α FA GA δ0 δ1 α0 FA0 GA0 FP GP
    have perturb := norm_actual_harmonic_perturbation_sub_C2_fields a b _ _
      (K f FA FA0 FP).1 (K g GA GA0 GP).1
    have E : T f-T g=fun x=> -normOriginalHarmonicPerturbation a b (normActualHarmonicAnchoredNewton (f-g)) x := by
      funext x
      rw [lin,perturb]
      simp only [Pi.sub_apply,T]
      ring
    rw [E]
    exact norm_actual_harmonic_weighted_source_neg _ _ _ _ (cost (f-g) H H0 FG)
  obtain ⟨f,fix,price⟩ := norm_weighted_holder_source_fixed_point (normHarmonicPower (1+δ))
    (normHarmonicPairPower (1+δ) α) w0 m0 T A q A0 Q0 small
    (by rw [T0];exact S) keep contraction
  have B0 : 0≤A/(1-q) := div_nonneg A0 (sub_pos.mpr small).le
  have E := K f (A/(1-q)) B0 price
  refine ⟨f,price,E.1,?_,?_⟩
  · unfold normActualHarmonicAnchoredNewton normActualHarmonicAnchoredKernel
    simp
  · intro x
    have J := congr_fun fix x
    rw [E.2.1 x]
    change s x-normOriginalHarmonicPerturbation a b (normActualHarmonicAnchoredNewton f) x=f x at J
    linarith only [J]

end
end EMClassification
#print axioms EMClassification.norm_actual_harmonic_solve_native_small_Poisson_perturbation
