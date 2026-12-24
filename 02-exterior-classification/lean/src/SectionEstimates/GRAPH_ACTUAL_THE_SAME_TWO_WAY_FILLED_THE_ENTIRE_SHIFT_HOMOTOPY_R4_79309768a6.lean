import TOD4_MAXIMAL_FILLING_SHIFT_R2
import TOD4_STATIONARY_CORE_ACTUAL_AFFINE_TIME_MOVES_ORIGINAL_NULL_TEMPORALITY_R3
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification.Tod4
noncomputable section


private theorem actualFilling_same_spatial_quadratic_two_vector_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E→L[ℝ] E→L[ℝ] ℝ) (pos : ∀ v,0≤h v v) (v w : E) :
    h (v+w) (v+w)≤2*h v v+2*h w w := by
  have R := pos (v-w)
  simp only [map_sub,sub_apply] at R
  simp only [map_add,add_apply]
  linarith only [R]

/-- The clock dilation is chosen once for each parameter, not
at different points along the path. Close to zero retain the same
spatial curves as at shift one. Their original timelikeness itself
bounds their spatial speeds, so the uniform slow clock does not
require a new family of paths or a timelike Killing field. -/
theorem actualFilling_same_paths_one_uniform_clock_for_the_whole_shift_interval
    (C : ℝ) (Cp : 0≤C) :
    let K := 4*(1+C)
    ∀ s∈Icc (0:ℝ) 1,∃ k : ℝ,0<k∧k≤K ∧
      ∀ (A : ℝ) (h : SpaceModel →L[ℝ] SpaceModel →L[ℝ] ℝ) (Z : SpaceModel),
        0 < A → (∀ w,0 ≤ h w w) → h Z Z ≤ (C ^ 2) * (A ^ 2) →
        ∀ (t : ℝ) (v : SpaceModel),0<t→filledADMShiftPair A h Z 1 (t,v) (t,v)<0→
        0<k*t ∧ filledADMShiftPair A h Z s (k*t,v) (k*t,v)<0 := by
  intro K s S
  have Kp : 0<K := by dsimp only [K]; positivity
  by_cases big : 1/K≤s
  · have s0 : 0<s := (one_div_pos.mpr Kp).trans_le big
    have Kb : 1/s≤K := by
      apply (div_le_iff₀ s0).mpr
      have p := (div_le_iff₀ Kp).mp big
      simpa only [mul_comm K s] using p
    refine ⟨1/s,one_div_pos.mpr s0,Kb,?_⟩
    intro A h Z _ _ _ t v t0 F
    have J := filledShift_dilate_preserves_timelike_path A h Z s (t,v) s0 S.2 t0 F
    have E : (1/s)*t=t/s := by rw [one_div,div_eq_mul_inv,mul_comm]
    change 0<(1/s)*t ∧ filledADMShiftPair A h Z s ((1/s)*t,v) ((1/s)*t,v)<0
    rw [E]
    exact ⟨J.1,J.2.2⟩
  · refine ⟨K,Kp,le_rfl,?_⟩
    intro A h Z A0 pos Zb t v t0 F
    have sK : s*K≤1 := ((lt_div_iff₀ Kp).mp (lt_of_not_ge big)).le
    have ik : 0≤s*(K*t) := mul_nonneg S.1 (mul_pos Kp t0).le
    have hk : s*(K*t)≤t := by
      rw [←mul_assoc]
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right sK t0.le)
    let V := v+t • Z
    have old : h V V<A ^ 2 *t ^ 2  := by
      change -(A ^ 2 *t*t)+h (v+(1*t) • Z) (v+(1*t) • Z)<0 at F
      simp only [one_mul] at F
      change h (v+t • Z) (v+t • Z)<A ^ 2 *t ^ 2 
      nlinarith only [F]
    have ht : h (t • Z) (t • Z)≤t ^ 2 *(C ^ 2 *A ^ 2 ) := by
      simp only [map_smul,smul_apply,smul_eq_mul]
      have H := mul_le_mul_of_nonneg_left Zb (sq_nonneg t)
      nlinarith only [H]
    have hneg : h (-(t • Z)) (-(t • Z))=h (t • Z) (t • Z) := by
      simp only [map_neg,neg_apply,neg_neg]
    have vv : h v v<2*(1+C ^ 2 )*(A ^ 2 *t ^ 2 ) := by
      have E : V+(-(t • Z))=v := by dsimp only [V]; exact add_neg_cancel_right v (t • Z)
      have J := actualFilling_same_spatial_quadratic_two_vector_bound h pos V (-(t • Z))
      rw [E,hneg] at J
      nlinarith only [J,old,ht]
    have sh : h ((s*(K*t)) • Z) ((s*(K*t)) • Z)≤t ^ 2 *(C ^ 2 *A ^ 2 ) := by
      have Q := (sq_le_sq₀ ik t0.le).mpr hk
      simp only [map_smul,smul_apply,smul_eq_mul]
      have U := mul_le_mul_of_nonneg_right Q (pos Z)
      have W := mul_le_mul_of_nonneg_left Zb (sq_nonneg t)
      nlinarith only [U,W]
    have Q := actualFilling_same_spatial_quadratic_two_vector_bound h pos v ((s*(K*t)) • Z)
    have PK : 4+6*C ^ 2 <K ^ 2  := by dsimp only [K]; nlinarith only [Cp,sq_nonneg C]
    have p := mul_lt_mul_of_pos_right PK (mul_pos (sq_pos_of_pos A0) (sq_pos_of_pos t0))
    refine ⟨mul_pos Kp t0,?_⟩
    change -(A ^ 2 *(K*t)*(K*t))+h (v+(s*(K*t)) • Z) (v+(s*(K*t)) • Z)<0
    nlinarith only [Q,vv,sh,p]

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

abbrev ActualFillingWrittenVector (_x : B) := SpaceModel
abbrev ActualFillingWrittenSpatialBlock (B : Type*) [TopologicalSpace B] [ChartedSpace SpaceModel B] :=
  (x : B)→ActualFillingWrittenVector x→L[ℝ] ActualFillingWrittenVector x→L[ℝ] ℝ

/-- Product pieces record the actual tangent pair of the same
filled metric. Orders are tested in the intrinsic graph coordinates,
without a lapse lower bound at unrelated cut charts. -/
def actualFillingOriginalSplitPiece
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
    (s : ℝ) (p q : ℝ×B) : Prop :=
  ∃ (t : ℝ→ℝ) (x : ℝ→B),
    (t 0,x 0)=p∧(t 1,x 1)=q∧ContinuousOn t (Icc (0:ℝ) 1)∧ContinuousOn x (Icc (0:ℝ) 1)∧
    ∀ r∈Ioo (0:ℝ) 1,DifferentiableAt ℝ t r∧MDifferentiableAt RModel CutModel x r∧
      let U := (deriv t r,mfderiv RModel CutModel x r (show ℝ from 1))
      0<U.1∧filledADMShiftPair (A (x r)) (h (x r)) (Z (x r)) s U U<0

set_option maxHeartbeats 15000000 in
/-- Re-use the same forward and backward paths in a fixed actual
smooth double on the entire shift continuation [0,1]. The
normalizing orbit and all spatial path components stay unchanged.
The inequality defining a true future graph conormal is invoked on
actual new path velocities; it is not a statement about T itself. -/
theorem actualFilling_the_true_split_path_clock_bounds_every_same_normalized_spacelike_graph_of_the_whole_shift_homotopy
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (x : B)→ActualFillingWrittenVector x)
    (C : ℝ) (Cp : 0≤C)
    (AP : ∀ x,0 < A x) (HP : ∀ x w,0 ≤ h x w w)
    (ZP : ∀ x,h x (Z x) (Z x) ≤ (C ^ 2) * ((A x) ^ 2))
    (x₀ : B) (a b : ℝ)
    (paths : ∀ x,
      Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (a,x₀) (0,x)∧
      Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) (0,x) (b,x₀)) :
    ∀ s∈Icc (0:ℝ) 1,∀ u : B→ℝ,ContMDiff CutModel RModel 1 u→u x₀=0→
      (∀ (x : B) (t : ℝ) (v : ActualFillingWrittenVector x),0<t→
        filledADMShiftPair (A x) (h x) (Z x) s (t,v) (t,v)<0→
        0<t-actualStationaryRealTangent (mfderiv CutModel RModel u x v)) →
      ∀ x,|u x|≤4*(1+C)*(|a|+|b|) := by
  intro s S u us un ori
  obtain ⟨k,kp,kb,K⟩ := actualFilling_same_paths_one_uniform_clock_for_the_whole_shift_interval C Cp s S
  let changeClock (z : ℝ×B) := (k*z.1,z.2)
  have one {p q : ℝ×B} (P : actualFillingOriginalSplitPiece A h Z 1 p q) :
      actualFillingOriginalSplitPiece A h Z s (changeClock p) (changeClock q) := by
    obtain ⟨t,x,p₀,q₀,tc,xc,T⟩ := P
    refine ⟨fun r=>k*t r,x,?_,?_,continuousOn_const.mul tc,xc,?_⟩
    · exact congrArg changeClock p₀
    · exact congrArg changeClock q₀
    · intro r R
      obtain ⟨td,xd,tp,F⟩ := T r R
      have dt : deriv (fun y=>k*t y) r=k*deriv t r := (td.hasDerivAt.const_mul k).deriv
      refine ⟨td.const_mul k,xd,?_⟩
      dsimp only
      rw [dt]
      exact K (A (x r)) (h (x r)) (Z (x r)) (AP _) (HP _) (ZP _)
        (deriv t r) (mfderiv RModel CutModel x r (show ℝ from 1)) tp F
  have tr {p q : ℝ×B} (P : Relation.TransGen (actualFillingOriginalSplitPiece A h Z 1) p q) :
      Relation.TransGen (actualFillingOriginalSplitPiece A h Z s) (changeClock p) (changeClock q) := by
    induction P with
    | single J => exact Relation.TransGen.single (one J)
    | tail _ J ih => exact ih.tail (one J)
  let D (p : ℝ×B) := p.1-u p.2
  have piece {p q : ℝ×B} (P : actualFillingOriginalSplitPiece A h Z s p q) : D p≤D q := by
    obtain ⟨t,x,p₀,q₀,tc,xc,T⟩ := P
    let d (r : ℝ) := t r-u (x r)
    have dc : ContinuousOn d (Icc (0:ℝ) 1) := tc.sub (us.continuous.comp_continuousOn xc)
    have dd (r : ℝ) (R : r∈Ioo (0:ℝ) 1) : DifferentiableAt ℝ d r∧0≤deriv d r := by
      obtain ⟨td,xd,tp,F⟩ := T r R
      have ud : MDifferentiableAt CutModel RModel u (x r) :=
        us.contMDiffAt.mdifferentiableAt (by simp)
      have fd : DifferentiableAt ℝ (u∘x) r :=
        mdifferentiableAt_iff_differentiableAt.mp (ud.comp r xd)
      refine ⟨td.sub fd,?_⟩
      have E := congrArg (fun L : TangentSpace RModel r→L[ℝ] TangentSpace RModel (u (x r))=>
        actualStationaryRealTangent (L (show ℝ from 1))) (mfderiv_comp r ud xd)
      rw [mfderiv_eq_fderiv] at E
      have R' : deriv (u∘x) r=
          actualStationaryRealTangent (mfderiv CutModel RModel u (x r)
            (mfderiv RModel CutModel x r (show ℝ from 1))) :=
        fd.hasFDerivAt.hasDerivAt.deriv.symm.trans E
      change 0≤deriv (t-(u∘x)) r
      rw [(td.hasDerivAt.sub fd.hasDerivAt).deriv,R']
      exact (ori _ _ _ tp F).le
    have mon : MonotoneOn d (Icc (0:ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) dc
      · intro r R
        rw [interior_Icc] at R
        exact (dd r R).1.differentiableWithinAt
      · intro r R
        rw [interior_Icc] at R
        exact (dd r R).2
    have R := mon (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
      (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) zero_le_one
    change D (t 0,x 0)≤D (t 1,x 1) at R
    rwa [p₀,q₀] at R
  have pathMon {p q : ℝ×B} (P : Relation.TransGen (actualFillingOriginalSplitPiece A h Z s) p q) :
      D p≤D q := by
    induction P with
    | single J => exact piece J
    | tail _ J ih => exact ih.trans (piece J)
  intro x
  have J := pathMon (tr (paths x).1)
  have L := pathMon (tr (paths x).2)
  change k*a-u x₀≤k*0-u x at J
  change k*0-u x≤k*b-u x₀ at L
  rw [un,sub_zero,mul_zero] at J L
  have ab : 0≤|a|+|b| := add_nonneg (abs_nonneg a) (abs_nonneg b)
  have ka := mul_le_mul_of_nonneg_left (neg_abs_le a) kp.le
  have lb := mul_le_mul_of_nonneg_left (le_abs_self b) kp.le
  have kE := mul_le_mul_of_nonneg_right kb ab
  rw [mul_neg] at ka
  have ba := mul_nonneg kp.le (abs_nonneg a)
  have bb := mul_nonneg kp.le (abs_nonneg b)
  rw [mul_add] at kE
  apply abs_le.mpr
  constructor <;> linarith only [J,L,ka,lb,kE,ba,bb]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualFilling_same_paths_one_uniform_clock_for_the_whole_shift_interval
#print axioms EMClassification.Tod4.actualFilling_the_true_split_path_clock_bounds_every_same_normalized_spacelike_graph_of_the_whole_shift_homotopy
