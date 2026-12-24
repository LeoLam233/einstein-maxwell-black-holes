import C30RSeatHorizontalCompactFloor
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

theorem c30rHalfBandPressureFloor (ε s L P : ℝ) (ep:0<ε) (lo:ε≤L)
    (s0:0≤s) (s1:s≤1/2) (pp:0<P) (contact:c30rScaledPhysicalLapse s L P≤c30rLocalMassRead s L) :
    (ε^(1/3:ℝ))^2/8≤P := by
  have sb : s≤1 := by linarith only [s1]
  have a:= (c30rContactIffRealConePrice s L P s0 sb (ep.trans_le lo) pp).mp contact
  have le : ε^(1/3:ℝ)≤L^(1/3:ℝ) := Real.rpow_le_rpow ep.le lo (by norm_num)
  have sq := pow_le_pow_left₀ (Real.rpow_nonneg ep.le (1/3:ℝ)) le 2
  have half : (1/2:ℝ)≤1-s^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr s1) (show 0≤1/2+s by linarith only [s0])]
  have l : 2*(ε^(1/3:ℝ))^2≤4*(1-s^2)*(L^(1/3:ℝ))^2 := by
    calc
      _ ≤ 2*(L^(1/3:ℝ))^2 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [half]) (sq_nonneg _)
  have powcap : (1+s)^4≤(2:ℝ)^4 := pow_le_pow_left₀ (by linarith only [s0]) (by linarith only [sb]) 4
  have bound := (l.trans a).trans (mul_le_mul_of_nonneg_right powcap pp.le)
  norm_num at bound
  linarith only [bound]

/-- Uniform a priori pressure and *measured* sharp lapse on each fixed
true compact core, valid down to s=0; it does not invoke an outer-end
estimate uniformly in the zero limit or a separate bound on the lapse. -/
theorem c30rTrueSharpCompactHalfBandLapse (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (K:Set (C30RBase H)) (kc:IsCompact K) (hf:∀p∈K,c30rOldKillingNormAtBase D p<1) :
    ∃ c>0,∀ p∈K,∀ s∈Icc (0:ℝ) (1/2),∀ u:C30RBase H→ℝ,
      let z:=c30rHeightPoint (c30rNativeHeight H u p) (c30rModelCenter H p)
      let f:=c30rHeightSlope (c30rNativeHeight H u p)
      let G:=c30rGSharpFromOriginal D Q p s
      let P:=stationaryGraphPressure G f z
      let L:=c30rSourceL D Q p s z
      0<P → c30rScaledPhysicalLapse s L P≤c30rLocalMassRead s L →
        c≤P ∧ 0< -chartB G z (stationaryGraphNormalCoord G f z) (eAxis 0) ∧
         -chartB G z (stationaryGraphNormalCoord G f z) (eAxis 0)≤(Real.sqrt c)⁻¹ := by
  obtain ⟨ε,ep,uniform⟩:=c30rTrueCompactSharpFactorFloor D Q K kc hf
  let c:ℝ:=(ε^(1/3:ℝ))^2/8
  have cp:0<c:=by unfold c;positivity
  refine ⟨c,cp,?_⟩
  intro p kp s hs u z f G P L pp upper
  have one : s≤1 := by linarith only [hs.2]
  have base:=c30rHalfBandPressureFloor ε s L P ep (uniform p kp s ⟨hs.1,one⟩ u) hs.1 hs.2 pp upper
  have phys:=c30rSharpMeasuredLapse G f z (c30rPhysicalSharp_symmetric D Q p s z) (c30rPressure_forces_metric_nonsingular G f z pp)
  rw [phys]
  exact ⟨base,inv_pos.mpr (Real.sqrt_pos.mpr pp),inv_anti₀ (Real.sqrt_pos.mpr cp) (Real.sqrt_le_sqrt base)⟩

#print axioms c30rTrueSharpCompactHalfBandLapse
end
end EMClassification.Tod4
