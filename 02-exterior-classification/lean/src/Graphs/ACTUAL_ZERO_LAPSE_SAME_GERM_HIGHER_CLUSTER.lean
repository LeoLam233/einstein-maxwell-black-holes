import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_SHORT_ORIGINAL_ORBIT_R3
import TOD4_GRAPH_ACTUAL_LAPSE_CLUSTER_FROM_HIGHER_TILTED_POINT

/-! C30R Lemma graphcompact's higher-height construction, with
the exact same written approximating graphs and the same original
Killing orbit. The local graph limit is supplied in the tilted
chart, while the zero-lapse cluster is measured in the original
stationary product. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open scoped Topology ContDiff
noncomputable section
variable {B : Type*} [PseudoMetricSpace B]

theorem actualGraph_same_tilted_zero_germ_forces_higher_original_zero_lapse
    (u L : ℕ→B→ℝ) (ε : ℕ→ℝ) (ε₀ : ∀ k,0<ε k)
    (i : ℕ→ℕ) (ic : Tendsto i atTop atTop)
    (X : (ℝ×SpaceModel)→B×ℝ) (x : B) (height : ℝ)
    (w q : SpaceModel→ℝ) (wₐ : ℕ→SpaceModel→ℝ)
    (p : ℝ→ℝ×SpaceModel) (T : ℝ×SpaceModel→ℝ×SpaceModel)
    (g : SpaceModel→ActualTiltedPhysicalPair) (n : SpaceModel→ℝ×SpaceModel)
    (R e t t₀ t₁ D C : ℝ) (R₀ : 0<R) (e₀ : 0<e)
    (tL : t₀<t) (tR : t<t₁) (D₀ : 0≤D) (C₀ : 0≤C)
    (P : p 0=(t,0)) (U : w 0=t)
    (wD : ∀ y∈ball (0:SpaceModel) R,DifferentiableAt ℝ w y)
    (wB : ∀ y∈ball (0:SpaceModel) R,‖fderiv ℝ w y‖≤D)
    (pD : ∀ s∈Icc (-e) e,HasDerivAt p (T (p s)) s)
    (clock : ∀ s∈Icc (-e) e,X (p s)=(x,height+s))
    (vert : ∀ y∈ball (0:SpaceModel) R,g y (n y) (1,0)≠0)
    (orth : ∀ y∈ball (0:SpaceModel) R,∀ z,g y (n y) (fderiv ℝ w y z,z)=0)
    (physical : ∀ y∈ball (0:SpaceModel) R,q y= -g y (n y) (T (w y,y)))
    (V : ∀ y∈ball (0:SpaceModel) R,∀ r∈Icc t₀ t₁,∀ s∈Icc t₀ t₁,
      ‖T (r,y)-T (s,y)‖≤C*|r-s|)
    (vanish : ∃ r>0,EqOn q 0 (ball (0:SpaceModel) r))
    (Xc : ∀ y∈ball (0:SpaceModel) R,ContinuousAt X (w y,y))
    (limit : ∀ y∈ball (0:SpaceModel) R,Tendsto (fun k=>wₐ k y) atTop (𝓝 (w y)))
    (same : ∀ y∈ball (0:SpaceModel) R,∀ᶠ k in atTop,
      (X (wₐ k y,y)).2=u (i k) ((X (wₐ k y,y)).1))
    (limitL : ∀ y∈ball (0:SpaceModel) R,
      Tendsto (fun k=>L (i k) ((X (wₐ k y,y)).1)) atTop (𝓝 (q y))) :
    ∃ h'∈graphZeroLapseHeights u L ε x,height<h' := by
  obtain ⟨r,r₀,Z⟩ := vanish
  let ρ := min R r
  have incR : ball (0:SpaceModel) ρ⊆ball (0:SpaceModel) R := ball_subset_ball (min_le_left _ _)
  have incr : ball (0:SpaceModel) ρ⊆ball (0:SpaceModel) r := ball_subset_ball (min_le_right _ _)
  have z : ∀ y∈ball (0:SpaceModel) ρ,-g y (n y) (T (w y,y))=0 :=
    fun y Y=>(physical y (incR Y)).symm.trans (Z (incr Y))
  obtain ⟨a,a₀,ae,J⟩ :=
    actualGraph_zero_lapse_fixed_tilted_patch_contains_short_original_orbit w p T g n
      ρ e t t₀ t₁ D C (lt_min R₀ r₀) e₀ tL tR D₀ C₀ P U
      (fun y Y=>wD y (incR Y)) (fun y Y=>wB y (incR Y)) pD
      (fun y Y=>vert y (incR Y)) (fun y Y=>orth y (incR Y)) z (fun y Y=>V y (incR Y))
  let s := a/2
  have sa : s∈Icc (-a) a := ⟨by dsimp [s]; linarith only [a₀], (half_lt_self a₀).le⟩
  have se : s∈Icc (-e) e := ⟨by linarith only [sa.1,ae],sa.2.trans ae⟩
  let y := (p s).2
  have yr : y∈ball (0:SpaceModel) ρ := (J s sa).1
  have EY : (w y,y)=p s := Prod.ext (J s sa).2.symm rfl
  have atHigher : X (w y,y)=(x,height+s) := by rw [EY]; exact clock s se
  have zeroY : q y=0 := Z (incr yr)
  have QL := limitL y (incR yr)
  rw [zeroY] at QL
  refine ⟨height+s,actualGraph_zero_lapse_cluster_reads_same_higher_tilted_root u L ε ε₀ i ic X y
    (fun k=>wₐ k y) (w y) (limit y (incR yr)) (Xc y (incR yr))
    (same y (incR yr)) QL x height s atHigher,?_⟩
  dsimp [s]; linarith only [a₀]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_tilted_zero_germ_forces_higher_original_zero_lapse
