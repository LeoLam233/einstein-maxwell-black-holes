import C30RTod5TheSameTrueSharpCoreComparisonGivesAStrictLowerPhysicalStationaryLapseR5
import C30RTod5TheSameUncutNativeStationaryHeightReadsEachFilledZerosOriginalClassicalEquationR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section

/-- The original finite cofinal solutions alone supply the classical
local source equations used in the sharp compact lapse argument.
The finite fills need not have the same underlying manifold.
Their local height and sixteen tensor slots are recognized in the
same true chart, at every real stationary height. On the retained
compact block the lower bound is for the signed measured lapse of
those very graphs and survives at the zero-parameter limit. -/
theorem c30rTod5_the_actual_cofinal_sharp_fills_pay_a_uniform_lower_bound_for_their_own_original_measured_lapse
    (Y : ℕ→Type*) [∀ n,TopologicalSpace (Y n)] [∀ n,T2Space (Y n)]
    [∀ n,ChartedSpace SpaceModel (Y n)] [∀ n,IsManifold CutModel ∞ (Y n)]
    (A : ∀ n,ActualSpatialMetricAtlas (Y n)) (D : ∀ n,ActualFillingNativeADMAtlas (A n))
    (b : ∀ n,Y n) (u : ∀ n,Y n→ᵇℝ) (r t : ℕ→ℝ) (s : ℝ) (ts : Tendsto t atTop (𝓝 s))
    (G : ℝ→Cov2) (w : ℕ→SpaceModel→ℝ)
    (C : ∀ n p,ContDiffOn ℝ ∞ (u n∘((A n).chart p).symm) ((A n).chart p).target)
    (P : ∀ n,(D n).pressureAdmissible (r n) (u n))
    (equation : ∀ n,actualFillingCompactADMPhysicalResidual (A n) (D n) (r n) (u n)=0)
    (V : Set SpaceModel) (Vo : IsOpen V) (K : Set SpaceModel) (Kc : IsCompact K) (KV : K⊆V)
    (N : ℕ) (lo hi : ℝ) (height : ∀ n≥N,∀ y∈V,w n y∈Icc lo hi)
    (chart : ∀ n≥N,V⊆((A n).chart (b n)).target)
    (readH : ∀ n≥N,EqOn (w n) (u n∘((A n).chart (b n)).symm) V)
    (readG : ∀ n≥N,∀ h y,y∈V→G (t n) (actualAxisRepack.symm (h,y))=
      (D n).metricAt (r n) (b n) (actualAxisRepack.symm (h,y)))
    (rooms : ∀ x∈K,Nonempty (C30RTod5SharpCoreComparisonOrbitRoom G t w s x V N)) :
    ∃ k≥N,∃ η>0,∀ n≥k,∀ y∈K,
      let z := actualGraphTiltedRepackImmersion (w n) y
      let ν := stationaryGraphNormalCoord (G (t n)) (actualGraphVerticalPhysicalSlope (w n)) z
      η< -chartB (G (t n)) z ν (eAxis 0) := by
  let L₀ (n : ℕ) (y : SpaceModel) : ℝ := by
    let z : SpaceTimeModel := actualGraphTiltedRepackImmersion (w n) y
    exact -chartB (G (t n)) z (stationaryGraphNormalCoord (G (t n)) (actualGraphVerticalPhysicalSlope (w n)) z) (eAxis 0)
  let L := fun n y=>max 0 (L₀ n y)
  have same (n : ℕ) (H : N≤n) :=
    c30rTod5_each_filled_physical_zero_pays_the_same_uncut_classical_stationary_flux_normal_pressure_and_lapse
      (A n) (D n) (r n) (b n) (u n) (C n) (P n) (equation n)
      V Vo (chart n H) (G (t n)) (w n) (readH n H) (readG n H)
  have Lread (n : ℕ) (H : N≤n) (y : SpaceModel) (Y : y∈V) : L n y=L₀ n y :=
    max_eq_right ((same n H).2 y Y).2.2.2.le
  let ε : ℕ→ℝ := fun n=>((n:ℝ)+1)⁻¹
  have ep (n : ℕ) : 0<ε n := inv_pos.mpr (by positivity)
  have en : Antitone ε := by
    intro a b ab
    have H : (a:ℝ)≤(b:ℝ) := by exact_mod_cast ab
    have addH : (a:ℝ)+1≤(b:ℝ)+1 := by linarith only [H]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr addH
  have ev : Tendsto ε atTop (𝓝 0) := by
    have T : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp T
  obtain ⟨k,H,kp,R⟩ :=
    c30rTod5_the_actual_sharp_core_equations_and_fixed_comparison_rooms_pay_their_own_positive_stationary_lapse_floor
      G t s ts w L V Vo K Kc KV N lo hi height (fun n P=>(same n P).1)
      (fun n P y Y=>((same n P).2 y Y).2.1) (fun n P y Y=>((same n P).2 y Y).1)
      (fun n y=>le_max_left _ _) Lread rooms ε en ep ev
  refine ⟨k,H,ε k,kp,?_⟩
  intro n hn y Y'
  change ε k<L₀ n y
  rw [←Lread n (H.trans hn) y (KV Y')]
  exact R n hn y Y'

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_cofinal_sharp_fills_pay_a_uniform_lower_bound_for_their_own_original_measured_lapse
