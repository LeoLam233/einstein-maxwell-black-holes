import TOD4_GRAPH_ACTUAL_TILTED_SAME_NATIVE_REPACK_R2

/-! A genuine smooth maximal limiting tilted patch with zero
original Killing lapse contains a segment of the same actual
Killing orbit and pays its zero lapse there. The lapse and the orbit's frame
cannot be independently substituted. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix
open Tod3.SpinClifford Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 1300000 in
theorem actualGraph_same_true_maximal_tilted_patch_contains_original_orbit_with_zero_lapse_along_the_very_same_segment
    (G : Cov2) (w : SpaceModel→ℝ) (n : SpaceModel→SpaceTimeModel)
    (T : SpaceTimeModel→SpaceTimeModel) (p : ℝ→SpaceTimeModel)
    (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (R e t t₀ t₁ B C : ℝ) (R₀ : 0<R) (e₀ : 0<e)
    (tL : t₀<t) (tR : t<t₁) (B₀ : 0≤B) (C₀ : 0≤C)
    (J : MapsTo (actualGraphTiltedRepackImmersion w) (ball (0:SpaceModel) R) U)
    (dim : Module.finrank ℝ SpaceTimeModel=4)
    (g : ∀ i k,ContDiffOn ℝ ∞ (fun y=>G y i k) U)
    (sym : ∀ y i k,G y i k=G y k i) (det : ∀ y∈U,(G y).det≠0)
    (ng : ∀ y∈U,∀ v,(∀ a,chartB G y a v=0)→v=0)
    (wc : ContDiffOn ℝ ∞ w (ball (0:SpaceModel) R))
    (nc : ContDiffOn ℝ ∞ n (ball (0:SpaceModel) R)) (tc : ContDiffOn ℝ ∞ T U)
    (TK : ∀ x∈ball (0:SpaceModel) R,normKillingNear G T (actualGraphTiltedRepackImmersion w x))
    (ortho : ∀ y∈ball (0:SpaceModel) R,∀ a,
      chartB G (actualGraphTiltedRepackImmersion w y) (n y)
        (fderiv ℝ (actualGraphTiltedRepackImmersion w) y a)=0)
    (unit : ∀ y∈ball (0:SpaceModel) R,
      chartB G (actualGraphTiltedRepackImmersion w y) (n y) (n y)= -1)
    (pos : ∀ x∈ball (0:SpaceModel) R,∀ a : Tangent,a≠0→
      0<spinPhysicalQuadratic (actualGraphImmersionNativeH G (actualGraphTiltedRepackImmersion w) x) a)
    (maximal : ∀ y∈ball (0:SpaceModel) R,
      actualGraphImmersionMaximalGauge G (actualGraphTiltedRepackImmersion w) n y=0)
    (q₀ : -graphWrittenPair G (actualGraphTiltedRepackImmersion w) n (T∘actualGraphTiltedRepackImmersion w) 0=0)
    (qP : ∀ x∈ball (0:SpaceModel) R,
      0≤ -graphWrittenPair G (actualGraphTiltedRepackImmersion w) n (T∘actualGraphTiltedRepackImmersion w) x)
    (P : actualAxisRepack (p 0)=(t,0)) (W : w 0=t)
    (wB : ∀ y∈ball (0:SpaceModel) R,‖fderiv ℝ w y‖≤B)
    (pD : ∀ s∈Icc (-e) e,HasDerivAt p (T (p s)) s)
    (vert : ∀ y∈ball (0:SpaceModel) R,
      chartB G (actualGraphTiltedRepackImmersion w y) (n y) (eAxis 0)≠0)
    (V : ∀ y∈ball (0:SpaceModel) R,∀ a∈Icc t₀ t₁,∀ b∈Icc t₀ t₁,
      ‖actualGraphTiltedRepackDirection T (a,y)-actualGraphTiltedRepackDirection T (b,y)‖≤C*|a-b|) :
    ∃ d,0<d ∧ d≤e ∧ ∀ s∈Icc (-d) d,
      (actualAxisRepack (p s)).2∈ball (0:SpaceModel) R ∧
      p s=actualGraphTiltedRepackImmersion w (actualAxisRepack (p s)).2 ∧
        -graphWrittenPair G (actualGraphTiltedRepackImmersion w) n
          (T∘actualGraphTiltedRepackImmersion w) (actualAxisRepack (p s)).2=0 := by
  let j := actualGraphTiltedRepackImmersion w
  let n' := fun y=>actualAxisRepack (n y)
  let p' := fun s=>actualAxisRepack (p s)
  let T' := actualGraphTiltedRepackDirection T
  let g' := actualGraphTiltedRepackPair G w
  have jc : ContDiffOn ℝ ∞ j (ball (0:SpaceModel) R) :=
    actualAxisRepack.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (wc.prodMk contDiffOn_id)
  have wD (x : SpaceModel) (X : x∈ball (0:SpaceModel) R) : DifferentiableAt ℝ w x :=
    ((wc x X).contDiffAt (isOpen_ball.mem_nhds X)).differentiableAt (by simp)
  obtain ⟨ρ,ρ₀,Z⟩ := actualGraph_same_tilted_maximal_patch_owns_zero_lapse_germ G j n T U Uo R R₀
    J dim g sym det ng jc nc tc TK ortho unit pos maximal q₀ qP
  let δ := min R ρ
  have dR : ball (0:SpaceModel) δ⊆ball (0:SpaceModel) R := ball_subset_ball (min_le_left _ _)
  have dρ : ball (0:SpaceModel) δ⊆ball (0:SpaceModel) ρ := ball_subset_ball (min_le_right _ _)
  have Z' (x : SpaceModel) (X : x∈ball (0:SpaceModel) δ) : -g' x (n' x) (T' (w x,x))=0 := by
    rw [show -g' x (n' x) (T' (w x,x))= -chartB G (j x) (n x) (T (j x)) from
      actualGraph_same_tilted_repack_signed_lapse G w n T x]
    exact Z (dρ X)
  obtain ⟨d,d₀,de,F⟩ := actualGraph_zero_lapse_fixed_tilted_patch_contains_short_original_orbit
    w p' T' g' n' δ e t t₀ t₁ B C (lt_min R₀ ρ₀) e₀ tL tR B₀ C₀ P W
    (fun y Y=>wD y (dR Y)) (fun y Y=>wB y (dR Y))
    (fun s S=>actualGraph_same_tilted_repack_original_orbit_derivative p T s (pD s S))
    (fun y Y=>by
      have E := actualGraph_same_tilted_repack_original_tall_time_axis G w n y
      change g' y (n' y) (1,0)=_ at E
      rw [E]
      exact vert y (dR Y))
    (fun y Y=>actualGraph_same_tilted_repack_original_hypersurface_normal G w n y (wD y (dR Y))
      (ortho y (dR Y))) Z' (fun y Y=>V y (dR Y))
  refine ⟨d,d₀,de,fun s S=>⟨dR (F s S).1,?_,?_⟩⟩
  · apply actualAxisRepack.injective
    rw [show actualAxisRepack (j (actualAxisRepack (p s)).2)=(w (p' s).2,(p' s).2) from
      actualAxisRepack.apply_symm_apply _]
    exact Prod.ext (F s S).2 rfl
  · exact Z (dρ (F s S).1)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_true_maximal_tilted_patch_contains_original_orbit_with_zero_lapse_along_the_very_same_segment
