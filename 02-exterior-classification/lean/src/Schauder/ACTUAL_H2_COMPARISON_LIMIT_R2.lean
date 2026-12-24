import TOD4_SCHAUDER_ACTUAL_SMOOTH_COMPARISON_ENERGY_R2
import TOD4_SCHAUDER_ACTUAL_STRONG_L2_MASS_OPERATIONS_R2

/-! Preserve exact smooth Newton comparison through the actual
compact H² approximation and Hölder-source approximation, with
all masses on the original Euclidean volume. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_H2_compensated_comparison_energy_limit
    (W f : ℕ→SpaceModel→ℝ)
    (Wc : ∀ n,ContDiff ℝ ∞ (W n)) (WK : ∀ n,HasCompactSupport (W n))
    (fC : ∀ n,ContDiff ℝ ∞ (f n)) (fK : ∀ n,HasCompactSupport (f n))
    (S : ℕ→ℝ) (hS : ∀ n,0<S n)
    (supp : ∀ n,tsupport (graphCoreLaplacian (W n)-f n)⊆closedBall (0:SpaceModel) (S n))
    (A P : SpaceModel→Ix3→Ix3→ℝ) (d g : SpaceModel→ℝ)
    (aI : ∀ i j,MemLp (fun x=>A x i j) 2 volume)
    (pI : ∀ i j,MemLp (fun x=>P x i j) 2 volume)
    (aS : ∀ n i j,MemLp (fun x=>graphCoreHessian (W n) x i j) 2 volume)
    (pS : ∀ n i j,MemLp (fun x=>graphCoreHessian (graphNewtonConvolution (f n)) x i j) 2 volume)
    (dI : MemLp d 2 volume) (gI : MemLp g 2 volume)
    (dS : ∀ n,MemLp (graphCoreLaplacian (W n)) 2 volume) (gS : ∀ n,MemLp (f n) 2 volume)
    (a₀ : ∀ i j,Tendsto (fun n=>∫ x,(graphCoreHessian (W n) x i j-A x i j)^2) atTop (𝓝 0))
    (p₀ : ∀ i j,Tendsto (fun n=>∫ x,(graphCoreHessian (graphNewtonConvolution (f n)) x i j-P x i j)^2)
      atTop (𝓝 0))
    (d₀ : Tendsto (fun n=>∫ x,(graphCoreLaplacian (W n) x-d x)^2) atTop (𝓝 0))
    (g₀ : Tendsto (fun n=>∫ x,(f n x-g x)^2) atTop (𝓝 0)) :
    (∫ x,∑ i : Ix3,∑ j : Ix3,(A x i j-P x i j)^2)=∫ x,(d x-g x)^2 := by
  let X := fun n (i j : Ix3) x=>graphCoreHessian (W n) x i j-
    graphCoreHessian (graphNewtonConvolution (f n)) x i j
  let Y := fun (i j : Ix3) x=>A x i j-P x i j
  let Z := fun n x=>graphCoreLaplacian (W n) x-f n x
  let T := fun x=>d x-g x
  have Xi (n : ℕ) (i j : Ix3) : MemLp (X n i j) 2 volume := (aS n i j).sub (pS n i j)
  have Yi (i j : Ix3) : MemLp (Y i j) 2 volume := (aI i j).sub (pI i j)
  have Zi (n : ℕ) : MemLp (Z n) 2 volume := (dS n).sub (gS n)
  have Ti : MemLp T 2 volume := dI.sub gI
  have sqI (w : SpaceModel→ℝ) (h : MemLp w 2 volume) : Integrable (fun x=>(w x)^2) volume := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  have L (i j : Ix3) : Tendsto (fun n=>∫ x,(X n i j x)^2) atTop (𝓝 (∫ x,(Y i j x)^2)) :=
    actualGraph_strongL2_mass_integral (fun n=>X n i j) (Y i j) (fun n=>Xi n i j) (Yi i j)
      (actualGraph_strongL2_sub_same_measure
        (fun n x=>graphCoreHessian (W n) x i j) (fun n x=>graphCoreHessian (graphNewtonConvolution (f n)) x i j)
        (fun x=>A x i j) (fun x=>P x i j) (fun n=>aS n i j) (fun n=>pS n i j) (aI i j) (pI i j) (a₀ i j) (p₀ i j))
  have M : Tendsto (fun n=>∫ x,(Z n x)^2) atTop (𝓝 (∫ x,(T x)^2)) :=
    actualGraph_strongL2_mass_integral Z T Zi Ti
      (actualGraph_strongL2_sub_same_measure (fun n=>graphCoreLaplacian (W n)) f d g dS gS dI gI d₀ g₀)
  have sums (p : Ix3→Ix3→SpaceModel→ℝ) (hp : ∀ i j,MemLp (p i j) 2 volume) :
      (∫ x,∑ i : Ix3,∑ j : Ix3,(p i j x)^2)=∑ i : Ix3,∑ j : Ix3,∫ x,(p i j x)^2 := by
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>sqI _ (hp i j)))]
    simp_rw [integral_finsetSum _ (fun j _=>sqI _ (hp _ j))]
  have N (n : ℕ) : (∑ i : Ix3,∑ j : Ix3,∫ x,(X n i j x)^2)=∫ x,(Z n x)^2 :=
    (sums (X n) (Xi n)).symm.trans
      (actualGraph_compact_Hessian_energy_same_comparison (W n) (f n) (Wc n) (WK n)
        (fC n) (fK n) (S n) (hS n) (supp n))
  have J := tendsto_finsetSum (Finset.univ : Finset Ix3) (fun i _=>
    tendsto_finsetSum (Finset.univ : Finset Ix3) (fun j _=>L i j))
  exact (sums Y Yi).trans (tendsto_nhds_unique J (M.congr (fun n=>(N n).symm)))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_H2_compensated_comparison_energy_limit
