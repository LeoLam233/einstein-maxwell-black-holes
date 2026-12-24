import TOD4_GRAPH_APPENDIX_ACTUAL_ORIGINAL_H2_R2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The original uniform true quotient data supply every weak
matrix slot on the same interior ball. The sequence and single
compact support are chosen before selecting an axis or slot. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_same_H2_from_physical_linear_family
    (u : SpaceModel→ℝ) (L : NNReal) (hu : LipschitzWith L u)
    (z : SpaceModel) (R ell0 B H : ℝ) (hR : 0<R) (hR₁ : R≤1)
    (hell0 : 0<ell0) (hB : 0≤B) (hH : 0<H)
    (data : ∀ k : Ix3,∀ h : ℝ,0 < |h| → |h|<H →
      Nonempty (ActualGraphLocalLinearWeakData
        (actualGraphDifferenceQuotient u (endUnitAxis k) h) (closedBall z (2*R)) ell0 B)) :
    let Ω : Opens SpaceModel := ⟨ball z (R/8),isOpen_ball⟩
    let μ := (volume : Measure SpaceModel).restrict Ω
    ∃ E≥0,∃ W : Ix3→Ix3→Lp ℝ 2 μ,
      (∀ i j,‖W i j‖≤Real.sqrt E) ∧
      ∀ i j φ,SmoothLocalTest Ω φ→
        (∫ x,φ x*W i j x ∂μ)=-(∫ x,chartDirectional (endUnitAxis i) φ x*
          fderiv ℝ u x (endUnitAxis j)) := by
  intro Ω μ
  obtain ⟨E,hE,P⟩ := actualGraph_uniform_local_linear_H1 ell0 B (L:ℝ) R
    hell0 hB L.coe_nonneg hR hR₁
  let a := min (H/2) (R/16)
  have ha : 0<a := lt_min (half_pos hH) (by positivity)
  let h := fun n : ℕ=>a*(1/((n:ℝ)+1))
  have hh (n : ℕ) : 0<h n := by simpa only [h] using mul_pos ha (by positivity : 0<1/((n:ℝ)+1))
  have hle (n : ℕ) : h n≤a := by
    have v : 1/((n:ℝ)+1)≤1 := (div_le_iff₀ (by positivity)).2 (by
      rw [one_mul]; exact le_add_of_nonneg_left (Nat.cast_nonneg _))
    simpa only [h,mul_one] using mul_le_mul_of_nonneg_left v ha.le
  have h0 : Tendsto h atTop (𝓝 0) := by
    simpa only [h,mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a)
  let η : ContDiffBump z := ⟨R/4,R/2,by positivity,by linarith only [hR]⟩
  have hη (i : Ix3) (n : ℕ) (x : SpaceModel) (hx : x∈ball z (R/8)) :
      η x=1 ∧ η (x+h n • endUnitAxis i)=1 := by
    have X : ‖x-z‖<R/8 := by simpa only [mem_ball,dist_eq_norm] using hx
    have I (j : Ix3) : ‖endUnitAxis j‖=1 := by
      rw [endUnitAxis_basis]
      exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one j
    constructor
    · apply η.one_of_mem_closedBall
      change x∈closedBall z (R/4)
      exact closedBall_subset_closedBall (by linarith only [hR]) (ball_subset_closedBall hx)
    · apply η.one_of_mem_closedBall
      rw [mem_closedBall,dist_eq_norm,show x+h n • endUnitAxis i-z=(x-z)+h n • endUnitAxis i by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hh n),I,mul_one]
      change _≤R/4
      have p := (hle n).trans (min_le_right (H/2) (R/16))
      linarith only [p,X,hR]
  have pay (i : Ix3) (n : ℕ) :
      (∫ y in ball z (R/8),‖fderiv ℝ (actualGraphDifferenceQuotient u (endUnitAxis i) (h n)) y‖^2)≤E := by
    have hp : |h n|<H := by
      rw [abs_of_pos (hh n)]
      exact ((hle n).trans (min_le_left (H/2) (R/16))).trans_lt (half_lt_self hH)
    obtain ⟨s⟩ := data i (h n) (abs_pos.mpr (hh n).ne') hp
    let w := actualGraphDifferenceQuotient u (endUnitAxis i) (h n)
    have bound (x : SpaceModel) : |w x|≤(L:ℝ) := by
      have E' := actualGraph_difference_quotient_lipschitz_bound u L hu x (endUnitAxis i) (h n) (hh n).ne'
      rw [endUnitAxis_basis,(EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i,mul_one] at E'
      simpa only [w,endUnitAxis_basis] using E'
    have Q := P w _ z _ (actualGraph_difference_quotient_lipschitz u L hu _ _)
      bound (closedBall_subset_closedBall (by linarith only [hR])) s
    have d : R*((1/4:ℝ)/2)=R/8 := by ring
    simpa only [d,w] using Q
  have each (i j : Ix3) : ∃ g : Lp ℝ 2 μ,‖g‖≤Real.sqrt E ∧
      ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ →
        (∫ x,φ x*g x ∂μ)=-(∫ x,chartDirectional (endUnitAxis i) φ x*
          fderiv ℝ u x (endUnitAxis j)) :=
    actualGraph_original_weak_Hessian_from_quotient_gradients u L hu z (R/8) E hE
    (endUnitAxis i) (endUnitAxis j) (by
      rw [endUnitAxis_basis]
      exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one j)
    η η.hasCompactSupport ((η.contDiff : ContDiff ℝ ∞ η).continuous.measurable)
    (fun x=>by rw [abs_of_nonneg η.nonneg]; exact η.le_one)
    h (fun n=>(hh n).ne') h0 (hη i) (pay i)
  choose W hW Wweak using each
  exact ⟨E,hE,W,hW,Wweak⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_H2_from_physical_linear_family
