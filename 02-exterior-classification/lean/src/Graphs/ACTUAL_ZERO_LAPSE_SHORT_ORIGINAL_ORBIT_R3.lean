import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_SAME_TILTED_ORBIT_ENTRY

/-! Short arcs of the original stationary orbit remain in
the zero-lapse tilted patch. The radius is obtained from the
actual continuous orbit, preserving the same time and spatial
coordinates through the whole smaller closed interval. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology ContDiff
noncomputable section

theorem actualGraph_zero_lapse_fixed_tilted_patch_contains_short_original_orbit
    (u : SpaceModel→ℝ) (p : ℝ→ℝ×SpaceModel) (T : ℝ×SpaceModel→ℝ×SpaceModel)
    (g : SpaceModel→ActualTiltedPhysicalPair) (n : SpaceModel→ℝ×SpaceModel)
    (R e₀ t t₀ t₁ B C : ℝ)
    (R₀ : 0<R) (e₀pos : 0<e₀) (tL : t₀<t) (tR : t<t₁)
    (B₀ : 0≤B) (C₀ : 0≤C) (P : p 0=(t,0)) (U : u 0=t)
    (uD : ∀ y∈ball (0:SpaceModel) R,DifferentiableAt ℝ u y)
    (uB : ∀ y∈ball (0:SpaceModel) R,‖fderiv ℝ u y‖≤B)
    (pD : ∀ s∈Icc (-e₀) e₀,HasDerivAt p (T (p s)) s)
    (vert : ∀ y∈ball (0:SpaceModel) R,g y (n y) (1,0)≠0)
    (orth : ∀ y∈ball (0:SpaceModel) R,∀ z,g y (n y) (fderiv ℝ u y z,z)=0)
    (zero : ∀ y∈ball (0:SpaceModel) R,-g y (n y) (T (u y,y))=0)
    (V : ∀ y∈ball (0:SpaceModel) R,∀ r∈Icc t₀ t₁,∀ s∈Icc t₀ t₁,
      ‖T (r,y)-T (s,y)‖≤C*|r-s|) :
    ∃ e,0<e ∧ e≤e₀ ∧ ∀ s∈Icc (-e) e,(p s).2∈ball (0:SpaceModel) R ∧ (p s).1=u (p s).2 := by
  have pC : ContinuousAt p 0 := (pD 0 ⟨by linarith only [e₀pos],e₀pos.le⟩).continuousAt
  have sp : ContinuousAt (fun s=>(p s).2) 0 := continuous_snd.continuousAt.comp pC
  have tp : ContinuousAt (fun s=>(p s).1) 0 := continuous_fst.continuousAt.comp pC
  have sP : (p 0).2=0 := congrArg Prod.snd P
  have tP : (p 0).1=t := congrArg Prod.fst P
  have uC : ContinuousAt u (p 0).2 := by
    rw [sP]; exact (uD 0 (mem_ball_self R₀)).continuousAt
  have ut : Tendsto (fun s=>u (p s).2) (𝓝 (0:ℝ)) (𝓝 (u (p 0).2)) :=
    uC.tendsto.comp sp.tendsto
  have Y : ball (0:SpaceModel) R∈𝓝 (p 0).2 := by rw [sP]; exact ball_mem_nhds _ R₀
  have T₁ : Ioo t₀ t₁∈𝓝 (p 0).1 := by rw [tP]; exact Ioo_mem_nhds tL tR
  have T₂ : Ioo t₀ t₁∈𝓝 (u (p 0).2) := by rw [sP,U]; exact Ioo_mem_nhds tL tR
  have sN : ∀ᶠ s in 𝓝 (0:ℝ),(p s).2∈ball (0:SpaceModel) R := sp.tendsto.eventually Y
  have tN : ∀ᶠ s in 𝓝 (0:ℝ),(p s).1∈Ioo t₀ t₁ := tp.tendsto.eventually T₁
  have uN : ∀ᶠ s in 𝓝 (0:ℝ),u (p s).2∈Ioo t₀ t₁ := ut.eventually T₂
  obtain ⟨δ,δ₀,S⟩ := Metric.eventually_nhds_iff.mp (sN.and (tN.and uN))
  let k := (1+B)*C
  have k₀ : 0≤k := mul_nonneg (by linarith only [B₀]) C₀
  let e := min (δ/2) (min e₀ (1/(2*(1+k))))
  have ePos : 0<e := lt_min (half_pos δ₀) (lt_min e₀pos (by positivity))
  have eB : e≤e₀ := (min_le_right _ _).trans (min_le_left _ _)
  have eS : e≤δ/2 := min_le_left _ _
  have eq : e≤1/(2*(1+k)) := (min_le_right _ _).trans (min_le_right _ _)
  have short : k*e<1 := by
    have h := (le_div_iff₀ (by positivity : 0<2*(1+k))).mp eq
    nlinarith only [h,ePos,k₀]
  have W (s : ℝ) (hs : s∈Icc (-e) e) :
      (p s).2∈ball (0:SpaceModel) R ∧ (p s).1∈Icc t₀ t₁ ∧ u (p s).2∈Icc t₀ t₁ := by
    have l : dist s 0<δ := by
      rw [Real.dist_eq,sub_zero,abs_lt]
      exact ⟨by linarith only [hs.1,eS,δ₀],by linarith only [hs.2,eS,δ₀]⟩
    obtain ⟨sB,sT,sU⟩ := S l
    exact ⟨sB,Ioo_subset_Icc_self sT,Ioo_subset_Icc_self sU⟩
  have p0 : (p 0).1=u (p 0).2 := by rw [tP,sP,U]
  have J := actualGraph_same_tilted_lapse_zero_neighborhood_contains_original_orbit
    u p T g n (ball (0:SpaceModel) R) t₀ t₁ B C e ePos B₀ C₀ short p0 uD uB W
    (fun s hs=>pD s ⟨by linarith only [hs.1,eB],hs.2.trans eB⟩) vert orth zero V
  exact ⟨e,ePos,eB,fun s hs=>⟨(W s hs).1,J s hs⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_zero_lapse_fixed_tilted_patch_contains_short_original_orbit
