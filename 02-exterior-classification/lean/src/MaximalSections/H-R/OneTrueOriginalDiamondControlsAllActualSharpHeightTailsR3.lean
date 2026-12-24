import C30RLead14OriginalCoreTransportR2
import C30RSeatHorizontalFuturePaths

namespace EMClassification.Tod4
open Set Filter Function Topology
open Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Manifold Topology ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M]
  [IsManifold CutModel ∞ S]

/-- The actual clock of a future graph is monotone along the original
piecewise differentiable timelike paths. No temporal coordinate for the
transformed metric, stationary timelike direction in the core, or
independent graph-height bound is used. -/
theorem c30rTod5_the_true_graph_clock_is_monotone_on_its_old_physical_causal_diamond
    (g : MetricField M) (V : (x : M)→TVec x) (K : Set M) (F : M→ℝ)
    (FC : ContinuousOn F K) (FD : ∀ x∈K,MDifferentiableAt STModel RModel F x)
    (pos : ∀ x∈K,∀ v : TVec x,FutureTimelike g V x v→
      0≤actualStationaryRealTangent (mfderiv STModel RModel F x v))
    {p q : M} (R : actualGraphTrueTimelikeConnectsOn g V K p q) : F p≤F q := by
  have edge {x y : M} (E : actualGraphTrueTimelikePieceOn g V K x y) : F x≤F y := by
    obtain ⟨c,a,b,domain,cc,cd⟩ := E
    have cF : ContinuousOn (F∘c) (Icc (0:ℝ) 1) := FC.comp cc domain
    have md (t : ℝ) (T : t∈Ioo (0:ℝ) 1) :
        MDifferentiableAt RModel RModel (F∘c) t :=
      (FD (c t) (domain (Ioo_subset_Icc_self T))).comp t (cd t T).1
    have mo : MonotoneOn (F∘c) (Icc (0:ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cF
      · intro t T
        rw [interior_Icc] at T
        exact (mdifferentiableAt_iff_differentiableAt.mp (md t T)).differentiableWithinAt
      · intro t T
        rw [interior_Icc] at T
        have J := mfderiv_comp t (FD (c t) (domain (Ioo_subset_Icc_self T))) (cd t T).1
        have D := congrArg (fun w : TangentSpace RModel t→L[ℝ]TangentSpace RModel (F (c t))=>
          actualStationaryRealTangent (w (show ℝ from 1))) J
        rw [mfderiv_eq_fderiv] at D
        have W := mdifferentiableAt_iff_differentiableAt.mp (md t T)
        have dF : deriv (F∘c) t=actualStationaryRealTangent
            (mfderiv STModel RModel F (c t) (velocity c t)) :=
          W.hasFDerivAt.hasDerivAt.deriv.symm.trans D
        rw [dF]
        exact pos (c t) (domain (Ioo_subset_Icc_self T)) (velocity c t) (cd t T).2
    simpa only [Function.comp_apply,a,b] using
      mo (left_mem_Icc.mpr (show (0:ℝ)≤1 by norm_num)) (right_mem_Icc.mpr (by norm_num))
        (show (0:ℝ)≤1 by norm_num)
  induction R with
  | single P => exact edge P
  | tail _ P ih => exact ih.trans (edge P)

variable {H : ClassificationInput (M:=M) (S:=S)}

/-- From the physical H one compact set of old paths controls all
later retained normalized heights for each true compared rank metric.
The observer may be the original nonstationary time direction; the
Killing generator need only give the unchanged distant reference
orbit. The result is local on the fixed retained path tube, so cut
extensions at early clocks and failure of the sharp product time to be
temporal in the interior are irrelevant. -/
theorem c30rTod5_one_actual_old_compact_diamond_bounds_all_retained_physical_rank_graph_heights
    (Q : ActualNormalizedErnstPotentials H)
    (z : SpaceModel) (zfar : H.R<‖z‖) (T : Set H.outside) (Tc : IsCompact T)
    (clock : M→ℝ) (base : M→C30RBase H) (base₀ : C30RBase H)
    (clock0 : ∀ x∈T,clock x.val=0)
    (ref : ∀ t,base (H.flow.eval t (H.selectedEnd.ι z))=base₀)
    (below : ∀ x∈H.outside,c30rOriginalF H x<1) :
    ∃ K : Set M,IsCompact K ∧ K⊆H.outside ∧
      ∃ C≥0,∀ (s : ℝ) (_sI : s∈Icc (0:ℝ) 1)
        (G : C30RBase H→ℝ),G base₀=0 →
        let F := fun x=>clock x-G (base x)
        ContinuousOn F K→(∀ x∈K,MDifferentiableAt STModel RModel F x)→
        (∀ x∈K,∀ v : TVec x,FutureTimelike (c30rGlobalSharpTensor Q s) H.timeDirection x v→
          0≤actualStationaryRealTangent (mfderiv STModel RModel F x v))→
        ∀ x∈T,|G (base x.val)|≤C := by
  obtain ⟨a,b,K,KC,KD,L⟩ :=
    H.actualGraph_the_original_compact_core_and_one_true_outer_line_pay_a_fixed_compact_timelike_path_window z zfar T Tc
  let f := fun t=>H.flow.eval t (H.selectedEnd.ι z)
  let C := |clock (f a)|+|clock (f b)|
  have C0 : 0≤C := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨K,KC,KD,C,C0,?_⟩
  intro s sI G GN F FC FD Cpos x X
  -- The old future cone is already contained in the true rank cone.
  have old (y : M) (Y : y∈K) (v : TVec y) (Fv : FutureTimelike H.g H.timeDirection y v) :
      0≤actualStationaryRealTangent (mfderiv STModel RModel F y v) := by
    have p := below y (KD Y)
    exact Cpos y Y v (c30rNativeSharpFutureForOriginalObserver Q s sI y p
      (H.timeDirection y) v (H.timelike_direction y) Fv.1 Fv.2)
  have lo := c30rTod5_the_true_graph_clock_is_monotone_on_its_old_physical_causal_diamond
    H.g H.timeDirection K F FC FD old (L x X).1
  have hi := c30rTod5_the_true_graph_clock_is_monotone_on_its_old_physical_causal_diamond
    H.g H.timeDirection K F FC FD old (L x X).2
  change F (f a)≤F x.val at lo
  change F x.val≤F (f b) at hi
  have rw₁ (t : ℝ) : F (f t)=clock (f t) := by
    change clock (f t)-G (base (f t))=clock (f t)
    rw [ref,GN,sub_zero]
  have rw₂ : F x.val= -G (base x.val) := by
    change clock x.val-G (base x.val)= -G (base x.val)
    rw [clock0 x X,zero_sub]
  rw [rw₁,rw₂] at lo
  rw [rw₂,rw₁] at hi
  have ca := neg_abs_le (clock (f a))
  have cb := le_abs_self (clock (f b))
  have A := abs_nonneg (clock (f a))
  have B := abs_nonneg (clock (f b))
  exact abs_le.mpr ⟨by dsimp only [C]; linarith only [hi,cb,A],
    by dsimp only [C]; linarith only [lo,ca,B]⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_graph_clock_is_monotone_on_its_old_physical_causal_diamond
#print axioms EMClassification.Tod4.c30rTod5_one_actual_old_compact_diamond_bounds_all_retained_physical_rank_graph_heights
