import TOD6_HORIZON_ACTUAL_CORNER_BUFFERED_FIRST_JET_HAS_LIMIT
import TOD2_WEDGE_ACTUAL_FIRST_JET_ON_ANCHORED_SEGMENT_R4

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "X" => E × ℝ
local notation "J" => ℝ × (X →L[ℝ] ℝ)

/-- The buffered physical Hessian estimate gives one actual
full first-jet at the selected interior side of the lip, both
for the central ray and uniformly for every original nearby point. -/
theorem horizon_corner_original_buffered_epigraph_jet_lim_receipts
    [ProperSpace J]
    (a : E→ℝ) (S : Set E) (hS : Convex ℝ S) (H C K ρ b : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hρ : 0 < ρ) (hb : 0 < b)
    (hBuffer : b+2*C*ρ < H) (hZ : 0∈S) (ha₀ : a 0 = 0)
    (hLipEdge : ∀ u∈S, ∀ v∈S, |a u-a v| ≤ C*‖u-v‖)
    (f : X → ℝ) (Kf : NNReal) (hf : LipschitzWith Kf f)
    (hReg : ∀ z∈originalWedgeEpigraph a S H, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hH : ∀ z∈originalWedgeEpigraph a S H, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K)
    (E₀ : ℝ) (hBound : ∀ z ∈ originalWedgeEpigraph a S H,
      ‖z.1‖ < ρ → z.2 < b → ‖normOriginalWedgeFirstJet f z‖ ≤ E₀) :
    ∃ j : J, Tendsto (fun t : ℝ => normOriginalWedgeFirstJet f (0,t)) (𝓝[>] (0:ℝ)) (𝓝 j) ∧
      ∀ r>0, ∃ l>0, ∀ z ∈ originalWedgeEpigraph a S H, ‖z‖ < l →
        ‖normOriginalWedgeFirstJet f z-j‖ < r := by
  let V := originalWedgeEpigraph a S H ∩ {z : X | ‖z.1‖ < ρ ∧ z.2 < b}
  let D : NNReal := ⟨K*(2*C+2),mul_nonneg hK (by linarith)⟩
  have hD : LipschitzOnWith D (fderiv ℝ f) V := by
    simpa only [V,D,sub_zero] using original_wedge_actual_first_jet_buffered_lipschitz
      a S hS H C K hC hK hLipEdge f hReg hH (0:E) ρ b hBuffer
  have hJ : LipschitzOnWith (max Kf D) (normOriginalWedgeFirstJet f) V := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have h1 := hf.dist_le_mul x y
    have h2 := hD.dist_le_mul x hx y hy
    change max (dist (f x) (f y)) (dist (fderiv ℝ f x) (fderiv ℝ f y)) ≤ _
    exact max_le ((h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left Kf D) dist_nonneg)))
      ((h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right Kf D) dist_nonneg)))
  have hBH : b < H := lt_of_le_of_lt (by nlinarith only [mul_nonneg hC hρ.le]) hBuffer
  have hVt (t : ℝ) (ht : t ∈ Ioo 0 b) : (0,t) ∈ V := by
    exact ⟨⟨hZ,ha₀.symm ▸ ht.1,ht.2.trans hBH⟩,by rwa [norm_zero],ht.2⟩
  have hClosure : (0:X) ∈ closure V := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hU
    let t := min ε b/2
    have ht : 0 < t := half_pos (lt_min hε hb)
    have htb : t < b := (half_lt_self (lt_min hε hb)).trans_le (min_le_right ..)
    have htε : t < ε := (half_lt_self (lt_min hε hb)).trans_le (min_le_left ..)
    refine ⟨(0,t),hBall (mem_ball_zero_iff.mpr ?_),hVt t ⟨ht,htb⟩⟩
    rw [Prod.norm_def,norm_zero,Real.norm_eq_abs,abs_of_pos ht,max_eq_right ht.le]
    exact htε
  obtain ⟨j,hj⟩ := horizon_corner_buffered_actual_first_jet_has_limit (normOriginalWedgeFirstJet f)
    V (max Kf D) hJ 0 hClosure 0 E₀ (fun z hz => mem_closedBall_zero_iff.mpr (hBound z hz.1 hz.2.1 hz.2.2))
  have hJetNear : ∀ r>0, ∃ l>0, ∀ z ∈ V, ‖z‖ < l → ‖normOriginalWedgeFirstJet f z-j‖ < r := by
    intro r hr
    have hMe : {z : X | dist (normOriginalWedgeFirstJet f z) j < r} ∈ 𝓝[V] (0:X) :=
      (Metric.tendsto_nhds.mp hj) r hr
    obtain ⟨U,hU,hImp⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hMe
    obtain ⟨l,hl,hLu⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨l,hl,fun z hz hZ => by
      have he := hImp ⟨hLu (mem_ball_zero_iff.mpr hZ),hz⟩; change dist (normOriginalWedgeFirstJet f z) j < r at he; rwa [dist_eq_norm] at he⟩
  have hRay : Tendsto (fun t : ℝ => normOriginalWedgeFirstJet f (0,t)) (𝓝[>] (0:ℝ)) (𝓝 j) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    obtain ⟨l,hl,hNear⟩ := hJetNear r hr
    have hM : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (min l b) := by
      refine (show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and ?_
      exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hl hb))
    filter_upwards [hM] with t ht
    rw [dist_eq_norm]
    apply hNear (0,t) (hVt t ⟨ht.1,ht.2.trans_le (min_le_right ..)⟩)
    rw [Prod.norm_def,norm_zero,Real.norm_eq_abs,abs_of_pos ht.1,max_eq_right ht.1.le]
    exact ht.2.trans_le (min_le_left ..)
  refine ⟨j,hRay,?_⟩
  intro r hr
  obtain ⟨l,hl,hNear⟩ := hJetNear r hr
  refine ⟨min l (min ρ b),lt_min hl (lt_min hρ hb),?_⟩
  intro z hz hz₀
  have hf₁ : ‖z.1‖ < ρ := ((le_max_left ..).trans_lt hz₀).trans_le
    ((min_le_right ..).trans (min_le_left ..))
  have hf₂ : z.2 < b := ((le_abs_self z.2).trans_lt ((le_max_right ..).trans_lt hz₀)).trans_le
    ((min_le_right ..).trans (min_le_right ..))
  exact hNear z ⟨hz,hf₁,hf₂⟩ (hz₀.trans_le (min_le_left ..))

end
end EMClassification
#print axioms EMClassification.horizon_corner_original_buffered_epigraph_jet_lim_receipts
