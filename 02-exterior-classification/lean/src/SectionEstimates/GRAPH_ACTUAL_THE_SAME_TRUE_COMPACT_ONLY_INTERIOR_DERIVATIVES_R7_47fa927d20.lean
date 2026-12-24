import TOD4_TOD5_GRAPH_ACTUAL_THE_HORIZONTAL_RANK_FAMILY_REUSES_THE_SAME_ORIGINAL_FUTURE_TIMELIKE_PATHS_ON_THE_TRUE_CORE_DIAMOND_R4
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Manifold Topology ContDiff
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] 

set_option maxHeartbeats 3300000 in
/-- A real stationary defining function increases on one
original timelike chain without requiring derivatives at
the piece joints. The velocity being tested is the actual
manifold velocity of the unchanged physical path. -/
theorem actualGraph_the_same_differentiable_physical_clock_is_monotone_along_its_real_timelike_carrier_chain
    (g : MetricField M) (V : (x : M)→TVec x) (L O : Set M) (Oo : IsOpen O) (LO : L⊆O)
    (d : M→ℝ) (D : ContMDiffOn STModel RModel 1 d O)
    (orient : ∀ x∈L,∀ v : TVec x,FutureTimelike g V x v→
      @LE.le ℝ (inferInstance : LE ℝ) 0 (mfderiv STModel RModel d x v))
    {p q : M} (h : actualGraphTrueTimelikeConnectsOn g V L p q) :
    d p≤d q := by
  have one {a b : M} (piece : actualGraphTrueTimelikePieceOn g V L a b) : d a≤d b := by
    obtain ⟨c,c0,c1,inside,cC,vel⟩ := piece
    let f : ℝ→ℝ := d∘c
    have fC : ContinuousOn f (Icc (0:ℝ) 1) := D.continuousOn.comp cC (fun _ h=>LO (inside h))
    have hD (t : ℝ) (T : t∈Ioo (0:ℝ) 1) : DifferentiableAt ℝ f t∧0≤deriv f t := by
      obtain ⟨cD,Ct⟩ := vel t T
      have C := inside (Ioo_subset_Icc_self T)
      have dD := (D.contMDiffAt (Oo.mem_nhds (LO C))).mdifferentiableAt (by simp)
      have DF : DifferentiableAt ℝ f t := mdifferentiableAt_iff_differentiableAt.mp (dD.comp t cD)
      refine ⟨DF,?_⟩
      have a := congrArg (fun A : ℝ→L[ℝ]ℝ=>A 1) (mfderiv_comp t dD cD)
      change (mfderiv RModel RModel f t (show TangentSpace RModel t from (1:ℝ)) : ℝ)=
        (mfderiv STModel RModel d (c t) (velocity c t) : ℝ) at a
      rw [mfderiv_eq_fderiv] at a
      have E : deriv f t=mfderiv STModel RModel d (c t) (velocity c t) :=
        DF.hasFDerivAt.hasDerivAt.deriv.symm.trans a
      rw [E]
      exact orient (c t) C (velocity c t) Ct
    have Mm : MonotoneOn f (Icc (0:ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) 1) fC
      · intro t T
        rw [interior_Icc] at T
        exact (hD t T).1.differentiableWithinAt
      · intro t T
        rw [interior_Icc] at T
        exact (hD t T).2
    have H := Mm (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
      (show (1:ℝ)∈Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) zero_le_one
    change d (c 0)≤d (c 1) at H
    rwa [c0,c1] at H
  induction h with
  | single h => exact one h
  | tail _ h ih => exact ih.trans (one h)

/-- Same compact carrier, same far orbit, and any number of
actual exhaustion graphs. Stationary normalization at the
fixed far spatial point yields bounded true graph heights on
every compact family of physical base representatives. -/
theorem actualGraph_one_true_fixed_far_orbit_bounds_the_heights_of_all_actual_stationary_graphs_on_its_compact_core
    {Y I : Type*}
    (g : I→MetricField M) (V : I→((x : M)→TVec x)) (L O K : Set M) (Oo : IsOpen O) (LO : L⊆O)
    (τ : M→ℝ) (b : M→Y) (u : I→Y→ℝ) (p q : M) (y₀ : Y) (a c : ℝ)
    (P : b p=y₀) (Q : b q=y₀)
    (norm : ∀ i,τ p-u i y₀=a∧τ q-u i y₀=c)
    (paths : ∀ i,∀ x∈K,actualGraphTrueTimelikeConnectsOn (g i) (V i) L p x∧
      actualGraphTrueTimelikeConnectsOn (g i) (V i) L x q)
    (D : ∀ i,ContMDiffOn STModel RModel 1 (fun x=>τ x-u i (b x)) O)
    (orient : ∀ i,∀ x∈L,∀ v : TVec x,FutureTimelike (g i) (V i) x v→
      @LE.le ℝ (inferInstance : LE ℝ) 0 (mfderiv STModel RModel (fun y=>τ y-u i (b y)) x v)) :
    ∀ i,∀ x∈K,τ x-c≤u i (b x)∧u i (b x)≤τ x-a := by
  intro i x X
  let d := fun x=>τ x-u i (b x)
  have A := actualGraph_the_same_differentiable_physical_clock_is_monotone_along_its_real_timelike_carrier_chain
    (g i) (V i) L O Oo LO d (D i) (orient i) (paths i x X).1
  have B := actualGraph_the_same_differentiable_physical_clock_is_monotone_along_its_real_timelike_carrier_chain
    (g i) (V i) L O Oo LO d (D i) (orient i) (paths i x X).2
  change τ p-u i (b p)≤τ x-u i (b x) at A
  change τ x-u i (b x)≤τ q-u i (b q) at B
  rw [P,(norm i).1] at A
  rw [Q,(norm i).2] at B
  exact ⟨by linarith only [B],by linarith only [A]⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_same_differentiable_physical_clock_is_monotone_along_its_real_timelike_carrier_chain
#print axioms EMClassification.Tod4.actualGraph_one_true_fixed_far_orbit_bounds_the_heights_of_all_actual_stationary_graphs_on_its_compact_core
