import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_OWNS_SAME_NATIVE_ORBIT
import TOD4_GRAPH_LAPSE_NO_ZERO_CLUSTER_R2

/-! Read the later point of the same original zero-lapse
orbit through a single limiting and approximating chart.
The differential geometry establishing the short orbit is
the actual maximal-patch theorem, not a new global claim. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open Tod3.ChartCovariance
open scoped Topology ContDiff
noncomputable section
variable {B : Type*} [PseudoMetricSpace B]

theorem actualGraph_true_native_short_orbit_forces_higher_same_zero_lapse_cluster
    (u L : ℕ→B→ℝ) (ε : ℕ→ℝ) (ε₀ : ∀ k,0<ε k)
    (i : ℕ→ℕ) (ic : Tendsto i atTop atTop)
    (w : SpaceModel→ℝ) (wₐ : ℕ→SpaceModel→ℝ) (p : ℝ→SpaceTimeModel)
    (X : (ℝ×SpaceModel)→B×ℝ) (x : B) (h R e : ℝ)
    (q : SpaceModel→ℝ) (Z : EqOn q 0 (ball (0:SpaceModel) R))
    (clock : ∀ s∈Icc (-e) e,X (actualAxisRepack (p s))=(x,h+s))
    (stay : ∃ d,0<d ∧ d≤e ∧ ∀ s∈Icc (-d) d,
      (actualAxisRepack (p s)).2∈ball (0:SpaceModel) R ∧
        p s=actualGraphTiltedRepackImmersion w (actualAxisRepack (p s)).2)
    (Xc : ∀ y∈ball (0:SpaceModel) R,ContinuousAt X (w y,y))
    (limit : ∀ y∈ball (0:SpaceModel) R,Tendsto (fun k=>wₐ k y) atTop (𝓝 (w y)))
    (same : ∀ y∈ball (0:SpaceModel) R,∀ᶠ k in atTop,
      (X (wₐ k y,y)).2=u (i k) ((X (wₐ k y,y)).1))
    (limitL : ∀ y∈ball (0:SpaceModel) R,
      Tendsto (fun k=>L (i k) ((X (wₐ k y,y)).1)) atTop (𝓝 (q y))) :
    ∃ a∈graphZeroLapseHeights u L ε x,h<a := by
  obtain ⟨d,d₀,de,E⟩ := stay
  let s := d/2
  have S : s∈Icc (-d) d := ⟨by dsimp [s]; linarith only [d₀],(half_lt_self d₀).le⟩
  have T : s∈Icc (-e) e := ⟨by linarith only [S.1,de],S.2.trans de⟩
  let y := (actualAxisRepack (p s)).2
  have Y : y∈ball (0:SpaceModel) R := (E s S).1
  have yP : actualAxisRepack (p s)=(w y,y) := by
    have A := congrArg actualAxisRepack (E s S).2
    change actualAxisRepack (p s)=actualAxisRepack (actualAxisRepack.symm (w y,y)) at A
    rwa [ContinuousLinearEquiv.apply_symm_apply] at A
  have endP : X (w y,y)=(x,h+s) := by rw [←yP]; exact clock s T
  have l := limitL y Y
  rw [Z Y] at l
  refine ⟨h+s,actualGraph_zero_lapse_cluster_reads_same_higher_tilted_root u L ε ε₀ i ic X y
    (fun k=>wₐ k y) (w y) (limit y Y) (Xc y Y) (same y Y) l x h s endP,?_⟩
  dsimp [s]
  linarith only [d₀]

theorem actualGraph_native_zero_cluster_still_inside_true_bounded_height_window
    (u L : ℕ→B→ℝ) (ε : ℕ→ℝ) (N : ℕ) (a b : ℝ) (x : B)
    (room : ∀ᶠ y in 𝓝 x,∀ n≥N,u n y∈Icc a b) :
    graphZeroLapseHeights u L ε x⊆Icc a b := by
  intro t T
  have P : ∀ᶠ z : B×ℝ in 𝓝 (x,t),z∈graphLateSmallLapse u L ε N→z.2∈Icc a b := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually room] with z Z U
    rcases U with ⟨n,Hn,E,_⟩
    exact E.symm ▸ Z n Hn
  have Z : (x,t)∈closure (graphLateSmallLapse u L ε N) := T N
  have Q : ∀ᶠ z : B×ℝ in 𝓝[graphLateSmallLapse u L ε N] (x,t),z.2∈Icc a b := by
    filter_upwards [nhdsWithin_le_nhds P,self_mem_nhdsWithin] with z E R
    exact E R
  let _ : (𝓝[graphLateSmallLapse u L ε N] (x,t)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp Z
  exact isClosed_Icc.mem_of_tendsto
    (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) Q

theorem actualGraph_native_graphcompact_uniform_lapse_from_neighbor_height_and_higher_own_orbits
    (u L : ℕ→B→ℝ) (ε : ℕ→ℝ) (εa : Antitone ε) (ε₀ : ∀ k,0<ε k)
    (K : Set B) (Kc : IsCompact K) (N : ℕ) (a b : ℝ)
    (room : ∀ x∈K,∀ᶠ y in 𝓝 x,∀ n≥N,u n y∈Icc a b)
    (higher : ∀ x∈K,∀ t∈graphZeroLapseHeights u L ε x,
      ∃ h∈graphZeroLapseHeights u L ε x,t<h) :
    ∃ k≥N,0<ε k ∧ ∀ n≥k,∀ x∈K,ε k<L n x := by
  apply graphLateLapse_uniform_from_no_cluster u L ε εa ε₀ K Kc a b N
  · intro n Hn x X
    exact (room x X).self_of_nhds n Hn
  · intro x X
    exact graphZeroLapseHeights_maximum_contradiction u L ε x a b
      (actualGraph_native_zero_cluster_still_inside_true_bounded_height_window u L ε N a b x (room x X))
      (higher x X)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_native_short_orbit_forces_higher_same_zero_lapse_cluster
#print axioms EMClassification.Tod4.actualGraph_native_zero_cluster_still_inside_true_bounded_height_window
#print axioms EMClassification.Tod4.actualGraph_native_graphcompact_uniform_lapse_from_neighbor_height_and_higher_own_orbits
