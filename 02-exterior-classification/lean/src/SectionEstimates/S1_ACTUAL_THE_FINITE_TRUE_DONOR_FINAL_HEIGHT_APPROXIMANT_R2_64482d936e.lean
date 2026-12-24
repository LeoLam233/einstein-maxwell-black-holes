import TOD4_TOD5_S1_ACTUAL_ONE_FINITE_NATIVE_BLEND_PICKS_ACCURACY_AFTER_THE_REAL_CONE_MARGINS_AND_FIXES_THE_OLD_ANNULUS
import TOD4_TOD5_S1_ACTUAL_ONE_REAL_POSITIVE_FINITE_PRICE_CAP_COVERS_ALL_TRUE_DEFORMATION_ROOMS_R2

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 6200000 in
/-- Before choosing a single smooth donor, take the finite
minimum of the true active-pair accuracy and cone margins.
Each donor may then be chosen independently at the *same*
smaller accuracy. Off-support pairs impose no derivative
condition; on the fixed annulus the active donor retains the
literal old height. This is the precise availability
quantifier needed by the finite physical blend. -/
theorem actualS1_one_common_positive_margin_from_the_real_finite_active_pairs_precedes_every_compact_blend_approximation
    {Y I J : Type*} [TopologicalSpace Y] [ChartedSpace SpaceModel Y] [IsManifold CutModel ∞ Y]
    (N A : Set Y) (S : Finset I) (T : Finset J) (χ : I→Y→ℝ) (f : Y→ℝ)
    (e : J→OpenPartialHomeomorph Y SpaceModel) (K : J→Set SpaceModel)
    (g : J→ActualS1BlendProduct→ActualS1BlendProduct→L[ℝ]ActualS1BlendProduct→L[ℝ]ℝ)
    (Prepared : I→ℝ→(Y→ℝ)→Prop)
    (donor : ∀ i∈S,∀ δ>0,∃ u : Y→ℝ,
      (∀ x∈N,x∈tsupport (χ i)→ContMDiffAt CutModel RModel ∞ u x) ∧
      (∀ x∈A,x∈tsupport (χ i)→u x=f x) ∧ Prepared i δ u)
    (pair : ∀ i∈S,∀ j∈T,∃ a>0,∃ m>0,
      ∀ δ∈Ioc (0:ℝ) a,∀ u : Y→ℝ,Prepared i δ u→
      ∀ x∈K j,(e j).symm x∈tsupport (χ i) →
        DifferentiableAt ℝ (u∘(e j).symm) x ∧
        |u ((e j).symm x)-f ((e j).symm x)|≤δ ∧
        ∀ v : ActualS1BlendProduct,
          g j (u ((e j).symm x),x) v v≤0→g j (u ((e j).symm x),x) v (1,0)<0→
          m*‖v‖≤v.1-fderiv ℝ (u∘(e j).symm) x v.2) :
    ∃ m>0,∀ δ>0,∃ u : I→Y→ℝ,
      (∀ i∈S,∀ x∈N,x∈tsupport (χ i)→ContMDiffAt CutModel RModel ∞ (u i) x) ∧
      (∀ y∈A,∀ i∈S,y∈tsupport (χ i)→u i y=f y) ∧
      ∀ j∈T,∀ x∈K j,∀ i∈S,(e j).symm x∈tsupport (χ i)→
        DifferentiableAt ℝ (u i∘(e j).symm) x∧
        |u i ((e j).symm x)-f ((e j).symm x)|≤δ∧
        ∀ v : ActualS1BlendProduct,
          g j (u i ((e j).symm x),x) v v≤0→g j (u i ((e j).symm x),x) v (1,0)<0→
          m*‖v‖≤v.1-fderiv ℝ (u i∘(e j).symm) x v.2 := by
  classical
  let W := S.product T
  have h (q : I×J) (Q : q∈W) :=
    pair q.1 (Finset.mem_product.mp Q).1 q.2 (Finset.mem_product.mp Q).2
  let a (q : I×J) := if K : q∈W then Classical.choose (h q K) else (1:ℝ)
  have a_price (q : I×J) (Q : q∈W) := show 0<a q ∧ ∃ m>0,∀ δ∈Ioc (0:ℝ) (a q),
      ∀ u : Y→ℝ,Prepared q.1 δ u→∀ x∈K q.2,(e q.2).symm x∈tsupport (χ q.1) →
        DifferentiableAt ℝ (u∘(e q.2).symm) x ∧
        |u ((e q.2).symm x)-f ((e q.2).symm x)|≤δ ∧
        ∀ v : ActualS1BlendProduct,
          g q.2 (u ((e q.2).symm x),x) v v≤0→g q.2 (u ((e q.2).symm x),x) v (1,0)<0→
          m*‖v‖≤v.1-fderiv ℝ (u∘(e q.2).symm) x v.2 from by
    simpa only [a,dite_eq_left Q] using Classical.choose_spec (h q Q)
  let b (q : I×J) := if Q : q∈W then Classical.choose (a_price q Q).2 else (1:ℝ)
  have B (q : I×J) (Q : q∈W) : 0<b q := by
    simpa only [b,dite_eq_left Q] using (Classical.choose_spec (a_price q Q).2).1
  obtain ⟨c,c₀,_,_,cost⟩ :=
    actualS1_finitely_many_actual_deformation_rooms_pay_one_positive_lower_and_one_finite_upper_price
      W a b b (fun _=>0) (fun _=>0) (fun _=>0) (fun q Q=>(a_price q Q).1) B B
  refine ⟨c,c₀,?_⟩
  intro δ δ₀
  let d := min δ c
  have d₀ : 0<d := lt_min δ₀ c₀
  let u (i : I) := if I' : i∈S then Classical.choose (donor i I' d d₀) else f
  have prep (i : I) (I' : i∈S) :
      (∀ x∈N,x∈tsupport (χ i)→ContMDiffAt CutModel RModel ∞ (u i) x) ∧
      (∀ x∈A,x∈tsupport (χ i)→u i x=f x) ∧ Prepared i d (u i) := by
    simpa only [u,dite_eq_left I'] using Classical.choose_spec (donor i I' d d₀)
  refine ⟨u,fun i I' =>(prep i I').1,fun x X i I' =>(prep i I').2.1 x X,?_⟩
  intro j J' x X i I' supp
  let q := (i,j)
  have Q : q∈W := Finset.mem_product.mpr ⟨I',J'⟩
  have lim : d∈Ioc (0:ℝ) (a q) := ⟨d₀,(min_le_right _ _).trans (cost q Q).1⟩
  have z := (Classical.choose_spec (a_price q Q).2).2 d lim (u i) (prep i I').2.2 x X supp
  refine ⟨z.1,z.2.1.trans (min_le_left _ _),?_⟩
  intro v cv fv
  have j' : c≤Classical.choose (a_price q Q).2 := by
    simpa only [b,dite_eq_left Q] using (cost q Q).2.1
  exact (mul_le_mul_of_nonneg_right j' (norm_nonneg v)).trans (z.2.2 v cv fv)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_common_positive_margin_from_the_real_finite_active_pairs_precedes_every_compact_blend_approximation
