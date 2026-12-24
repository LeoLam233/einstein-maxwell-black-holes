import C30RTod5OnePhysicalFutureColumnOrientsTheWholeTrueSharpGraphWithoutTemporalStationaryTimeR3
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIENTED_LORENTZ_PRESSURE_CHAMBER_OF_THE_TRUE_STATIONARY_GRAPH_RETAINS_EVERY_CHORD_EVEN_WHEN_KILLING_IS_SPACELIKE_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- Once the same late retained graph has temporal pressure on its
true nearby physical parameters, its future sign cannot flip.
A future affine vector of the actual family, not the stationary
Killing field or the old affine conormal, is used for all signs.
Its time component one is exactly the affine observer column
needed by the real tilted comparison room. -/
theorem c30rTod5_one_actual_retained_reference_clock_stays_future_across_its_whole_true_temporal_parameter_block
    (G : ℝ→Cov2) (z : SpaceTimeModel) (σ : SpaceTimeModel→ℝ)
    (S : Set ℝ) (Sc : IsPreconnected S) (v : ℝ→SpaceModel)
    (Vc : ContinuousOn v S)
    (metric : ∀ s∈S,IsUnit (G s z).det ∧ (G s z).transpose=G s z ∧
      ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,chartB (G s) z a b=graphMinkowskiPair (L a) (L b))
    (pressure : ∀ s∈S,0<graphActualClockSquare (G s) σ z)
    (time : ∀ s∈S,let W := actualAxisRepack.symm ((1:ℝ),v s); chartB (G s) z W W<0)
    (seed : ∃ s∈S,0<fderiv ℝ σ z (actualAxisRepack.symm ((1:ℝ),v s))) :
    let W (s : ℝ) := actualAxisRepack.symm ((1:ℝ),v s)
    ∀ s∈S,0<fderiv ℝ σ z (W s) ∧
      ∀ n : SpaceTimeModel,chartB (G s) z n n=(-1:ℝ)→chartB (G s) z n (W s)<0→
        1≤ -chartB (G s) z n (graphActualTemporalObserver (G s) σ z) := by
  intro W
  let a : ℝ→ℝ := fun r=>fderiv ℝ σ z (W r)
  have C : ContinuousOn a S := (fderiv ℝ σ z).continuous.comp_continuousOn
    (actualAxisRepack.symm.continuous.comp_continuousOn (continuousOn_const.prodMk Vc))
  have nz (r : ℝ) (R : r∈S) : a r≠0 := by
    obtain ⟨D,_,L,J⟩ := metric r R
    let N := graphActualTemporalObserver (G r) σ z
    have Q : chartB (G r) z N N= -1 := actualGraph_temporalObserver_unit (G r) σ z D (pressure r R)
    have w : chartB (G r) z (W r) (W r)<0 := time r R
    have E := c30rLead14_actual_clock_observer_pairs_with_the_original_clock (G r) σ z (W r) D
    change chartB (G r) z (W r) N= -(graphActualClockSquare (G r) σ z)^(-(1/2):ℝ)*a r at E
    rw [J] at Q w E
    intro zero
    rw [zero,mul_zero] at E
    exact c30rTod5_written_timelike_pair_does_not_vanish _ _ w (by rw [Q]; norm_num) E
  have pos (r : ℝ) (R : r∈S) : 0<a r := by
    obtain ⟨p,P,p₀⟩ := seed
    by_contra! r₀
    obtain ⟨q,Q,zero⟩ := (Sc.image a C).Icc_subset
      (mem_image_of_mem a R) (mem_image_of_mem a P) ⟨r₀,p₀.le⟩
    exact nz q Q zero
  intro r R
  refine ⟨pos r R,?_⟩
  intro n nSq nW
  obtain ⟨D,sym,L,J⟩ := metric r R
  let N := graphActualTemporalObserver (G r) σ z
  have nref : chartB (G r) z N N= -1 :=
    actualGraph_temporalObserver_unit (G r) σ z D (pressure r R)
  have w : chartB (G r) z (W r) (W r)<0 := time r R
  have A : chartB (G r) z (W r) N<0 := by
    rw [c30rLead14_actual_clock_observer_pairs_with_the_original_clock (G r) σ z (W r) D]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.rpow_pos_of_pos (pressure r R) _)) (pos r R)
  have B : chartB (G r) z N (W r)<0 := by
    rw [c30rLead14_written_symm_of_same_matrix (G r) z N (W r)
      (fun i j=>(congrArg (fun Q : Matrix Ix4 Ix4 ℝ=>Q i j) sym).symm)]
    exact A
  change 1≤ -chartB (G r) z n N
  rw [J] at nSq nref nW B w ⊢
  have n₀ : graphMinkowskiPair (L n) (L n)<0 := by rw [nSq]; norm_num
  have N₀ : graphMinkowskiPair (L N) (L N)<0 := by rw [nref]; norm_num
  rcases c30rLead14_minkowski_negative_pair_has_the_same_time_sign (L n) (L (W r)) n₀ w nW with h|h
  · rcases c30rLead14_minkowski_negative_pair_has_the_same_time_sign (L N) (L (W r)) N₀ w B with k|k
    · exact actualGraph_true_same_future_lorentz_square_floor_also_bounds_the_mixed_pair (L n) (L N) 1
        zero_le_one h.1.le k.1.le (by rw [nSq]; norm_num) (by rw [nref]; norm_num)
    · exact (lt_asymm h.2 k.2).elim
  · rcases c30rLead14_minkowski_negative_pair_has_the_same_time_sign (L N) (L (W r)) N₀ w B with k|k
    · exact (lt_asymm k.2 h.2).elim
    · have E := actualGraph_true_same_future_lorentz_square_floor_also_bounds_the_mixed_pair (-L n) (-L N) 1
        zero_le_one (neg_nonneg.mpr h.1.le) (neg_nonneg.mpr k.1.le)
        (by rw [(c30rLead14_minkowski_sign_neg_read (L n) (L n)).2.2,nSq]; norm_num)
        (by rw [(c30rLead14_minkowski_sign_neg_read (L N) (L N)).2.2,nref]; norm_num)
      rwa [(c30rLead14_minkowski_sign_neg_read (L n) (L N)).2.2] at E

#print axioms c30rTod5_one_actual_retained_reference_clock_stays_future_across_its_whole_true_temporal_parameter_block
end
end EMClassification.Tod4
